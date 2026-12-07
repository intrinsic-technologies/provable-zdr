import ProvableZdr.Llama2c.Musl.Stdio.PipeWrite.Callback
import ProvableZdr.Llama2c.Musl.Stdio.TimerFrame
import ProvableZdr.Llama2c.Musl.Stdio.Close

namespace ProvableZdr.Llama2c.Musl.Stdio.PipeWrite
open X86 X86Proofs LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.VM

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

/-- The descriptor table still excludes armed timerfds after the accepted pipe
    reply, its two phase changes, and the writer's FILE updates. -/
theorem Post.reachable {s : KernelState} {tid c fd id before raw k resumed w o}
    (post : Post c fd id tid before raw k resumed w o)
    (quiet : ReachableTimersQuiet {s with external := c.mem} tid) :
    ReachableTimersQuiet {s with external := o.store} tid := by
  obtain ⟨prior,times,entered⟩ := post.entered
  have prepared : ReachableTimersQuiet {s with external := WriteRequest.prepared c} tid := by
    obtain ⟨_,eq⟩ := (WriteRequest.frame c).eq
    rw [eq]; exact quiet
  have start := expiredReachableTimers (s := {s with external := WriteRequest.prepared c}) times prepared
  have pending := phaseQuiet (s := {s with external := prior}) entered
    (entered.current.symm.trans post.current) start
  have effected := effectQuiet (s := {s with external := before.external}) post.effect pending
  have returned := phaseQuiet (s := {s with external := k}) post.phase
    (post.effect.memory.1.trans post.current) effected
  obtain ⟨_,eq⟩ := post.returned.frame.eq
  rw [eq]; exact returned

end ProvableZdr.Llama2c.Musl.Stdio.PipeWrite
