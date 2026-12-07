import ProvableZdr.Llama2c.Musl.Stdio.VfprintfPipeReturn
import ProvableZdr.Llama2c.Musl.Stdio.SeekTimerCall

namespace ProvableZdr.Llama2c.Musl.Stdio.Vfprintf
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.VM Img StackWords

private theorem lookupCurrent {s : KernelState} {tid : Tid} (cur : s.external.current = some tid)
    (fd : DescriptorNumber) :
    descriptorFile? s tid fd = (do
      let tbl ← s.external.currentFileTable?
      let entry ← tbl.descriptors.get? fd
      s.external.openFiles.openFiles.get? entry.openFileId) := by
  simp only [descriptorFile?,KernelData.currentFileTable?,KernelData.currentTask?,cur,Option.bind_some]
  cases s.external.task? tid <;> rfl

private theorem phaseQuiet {s : KernelState} {k tid} (phase : PhaseChanged s.external k tid)
    (cur : s.external.current = some tid) (quiet : ReachableTimersQuiet s tid) :
    ReachableTimersQuiet {s with external := k} tid := by
  intro fd f state deadline found timer
  apply quiet fd f state deadline _ timer
  rw [lookupCurrent cur, ←Close.phase_table phase cur]
  have files : k.openFiles = s.external.openFiles := by
    have eq := congrArg KernelData.openFiles phase.eq_tasks
    exact eq
  rw [←files]
  exact (lookupCurrent (s:={s with external := k}) (phase.current.trans cur) fd) ▸ found

private theorem epollQuiet {s : KernelState} {tid : Tid} (quiet : ReachableTimersQuiet s tid)
    (f : Epoll.State → Epoll.State) :
    ReachableTimersQuiet {s with external := {s.external with openFiles := s.external.openFiles.mapEpolls f}} tid := by
  intro fd opened state deadline found timer
  unfold descriptorFile? at found
  dsimp only at found
  cases t : s.external.task? tid with
  | none => simp [KernelData.task?] at t found; simp [t] at found
  | some task =>
    change (s.external.task? tid >>= _) = _ at found
    simp only [t] at found
    change (s.external.fileTable? task.fileTable >>= _) = _ at found
    cases tab : s.external.fileTable? task.fileTable with
    | none => simp [tab] at found
    | some table =>
      simp only [tab] at found
      simp only [Std.TreeMap.get?_eq_getElem?, Bind.bind] at found
      cases entry : table.descriptors[fd]? with
      | none => simp [entry] at found
      | some e =>
        simp only [entry,Option.bind_some,OpenFileTable.mapEpolls,
          Std.TreeMap.getElem?_map] at found
        cases orig : s.external.openFiles.openFiles[e.openFileId]? with
        | none => simp [orig] at found
        | some old =>
          simp only [orig, Option.map_some, Option.some.injEq] at found
          split at found
          · subst opened; contradiction
          all_goals
            subst opened
            apply quiet fd old state deadline _ timer
            simpa [descriptorFile?,t,tab,entry,Std.TreeMap.get?_eq_getElem?] using orig

private theorem effectQuiet {s : KernelState} {id bytes raw k tid}
    (h : PipeWrite.Effect s.external id bytes raw k) (quiet : ReachableTimersQuiet s tid) :
    ReachableTimersQuiet {s with external := k} tid := by
  have published (q : LinuxUser.Pipe) : ReachableTimersQuiet {s with external := Pipe.afterWrite s.external id q} tid :=
    epollQuiet (s := {s with external := {s.external with pipes := s.external.pipes.insert id q}}) quiet _
  cases h <;> first | exact quiet | exact published _

/-- The formatted pipe diagnostic retains the actual timer history on entry
    and the reachable-timer invariant after the FILE buffer is restored. -/
structure PipeTempPost (s : KernelState) (tid : Tid) (c writer : Call) (result : Out) : Prop where
  returned : c.Returns result
  flush : ∃ prior before raw k resumed w o id,
    TimersExpired (WriteRequest.prepared writer) prior ∧ PhaseChanged prior before.external tid ∧
    PipeWrite.Post writer 2 id tid before raw k resumed w o ∧
    result.store = restored c (unbuffer c o.store)
  quiet : ReachableTimersQuiet {s with external := result.store} tid

set_option maxRecDepth 8192 in
theorem pipeTempPost {s : KernelState} {tid c writer id before raw k resumed w o result}
    (mem : s.external = writer.mem) (quiet : ReachableTimersQuiet s tid)
    (post : PipeWrite.Post writer 2 id tid before raw k resumed w o)
    (ret : c.Returns result) (store : result.store = restored c (unbuffer c o.store)) :
    PipeTempPost s tid c writer result := by
  obtain ⟨prior,times,entered⟩ := post.entered
  refine ⟨ret,⟨prior,before,raw,k,resumed,w,o,id,times,entered,post,store⟩,?_⟩
  have prepared : ReachableTimersQuiet {s with external := WriteRequest.prepared writer} tid := by
    obtain ⟨bk,eq⟩ := (WriteRequest.frame writer).eq
    rw [eq, ←mem]; exact quiet
  have start := expiredReachableTimers (s := {s with external := WriteRequest.prepared writer}) times prepared
  have pending := phaseQuiet (s := {s with external := prior}) entered
    (entered.current.symm.trans post.current) start
  have effected := effectQuiet (s := {s with external := before.external}) post.effect pending
  have returned := phaseQuiet (s := {s with external := k}) post.phase
    (post.effect.memory.1.trans post.current) effected
  obtain ⟨bk,eq⟩ := post.returned.frame.eq
  have final := (unbufferFrame c o.store).trans (KeptBytes.store (unbuffer c o.store)
    (stream c) (memLoad (unbuffer c o.store) (stream c) 32 ||| memLoad (unbuffer c o.store) (errSlot c) 32))
  obtain ⟨_,finalEq⟩ := final.eq
  rw [store,show restored c (unbuffer c o.store) = _ from finalEq,eq]
  exact returned

end ProvableZdr.Llama2c.Musl.Stdio.Vfprintf
