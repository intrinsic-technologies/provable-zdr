import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointRawOpen
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointMmapSource
import ProvableZdr.Llama2c.Calls.OpenReply

namespace ProvableZdr.Llama2c.ReadCheckpoint
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Img Musl.Stdio Composition

theorem Opened.timers {k k' inode} (h : Opened k inode) (hist : TimersExpired k k') : Opened k' inode := by
  obtain ⟨tab,fd,sel,seen,file⟩ := h
  exact ⟨tab,fd,(expiredSelection hist).1.trans sel,seen,expiredRegular hist file rfl⟩

private theorem timerMachine {a b : KernelData} {tid writes}
    (fr : Musl.CallsKeptApart a b tid id writes) (cur : a.current = some tid) (ready : Musl.CallsReady a) :
    Musl.CallsReady b ∧ b.currentProcess? = a.currentProcess? := by
  obtain ⟨⟨task,ph,out,found,time,dst⟩,_⟩ := fr
  let mid := a.setTask tid {task with phase := ph}
  have old : a.currentTask? = some task := by simp [KernelData.currentTask?,cur,found]
  have now : mid.currentTask? = some {task with phase := ph} := by
    simp [mid,KernelData.currentTask?,cur,task?_setTask]
  have dry : Musl.CallsReady mid := by
    refine ⟨ready.quiet.updateTask found rfl (·.withPhase ph),⟨ready.kvm.files,ready.kvm.vms⟩,?_⟩
    intro u pc h
    apply ready.noHandler u pc
    apply (HandlerAt.congr (k₀:=a) (k:=mid) ?_ rfl).mp h
    change (mid.task? u).map Task.process = (a.task? u).map Task.process
    by_cases eq : u = tid
    · subst u; simp [mid,task?_setTask,found]
    · simp [mid,task?_setTask,Ne.symm eq]
  have live := Musl.CallsReady.expiryKeeps.along time dry
  have proc {m n} (h : TimersExpired m n) : n.currentProcess? = m.currentProcess? := by
    induction h with
    | refl => rfl
    | expire _ _ _ _ _ ih => exact ih
  rw [dst]
  refine ⟨⟨live.quiet,⟨live.kvm.files,live.kvm.vms⟩,live.noHandler⟩,(proc time).trans ?_⟩
  change mid.currentProcess? = a.currentProcess?
  rw [KernelData.currentProcess?,now,KernelData.currentProcess?,old]; rfl

private theorem timerOpenSys {m mid dst out : KernelData} {tid model tokenizer raw ws vs}
    (before : Musl.CallsKeptApart m mid tid id ws)
    (ret : OpenEntry.Returned mid false model tokenizer raw dst)
    (after_ : Musl.CallsKeptApart dst out tid id vs)
    (cur : m.current = some tid) (fs : out.fileSystem = m.fileSystem)
    (frame : Musl.UnmappedKept m out) (sys : Mallocng.HeapSys m) : Mallocng.HeapSys out := by
  have first := timerMachine before cur sys.ready
  have effect := Calls.returnedSame ret
  have active := (Fopen.memory ret).1.trans (before.current.trans cur)
  have last := timerMachine after_ active (effect.2.1 first.1)
  have sel := (after_.currentSpace active).trans (effect.1.space.trans (before.currentSpace cur))
  obtain ⟨space,frontier,_⟩ := frame
  refine ⟨last.1,sel ▸ sys.space,⟨?_,?_⟩,?_,last.2.trans (effect.2.2.trans first.2) ▸ sys.process⟩
  · intro pg kept; exact frontier ▸ sys.allocated.files pg (fs ▸ kept)
  · intro x pg off loc; exact frontier ▸ sys.allocated.mapped x pg off (space ▸ loc)
  · intro x mp pg hit write back; exact fs ▸ sys.files x mp pg (space ▸ hit) write back

/-- What block 18 receives from the raw open of the checkpoint path. The file
    description belongs to the actual successful call, including intervening expiries. -/
structure RawReopenFrame (c : Call) (o : Fdopen.Out) (inode : FileId) : Prop where
  fileSystem : o.store.fileSystem = c.mem.fileSystem
  heap : Mallocng.HeapSys c.mem → Mallocng.HeapSys o.store
  settings : o.store.hostFacts.settings = c.mem.hostFacts.settings
  space : Memory.space o.store = Memory.space c.mem
  rsp : word o.values 4 = c.rsp + 8
  saved : RegistersPreserved Musl.calleeSaved c.args o.values
  wordAt : ∀ p : Ptr, p.toNat+8 ≤ Memory.userLimit →
    Apart c.mem p 8 (Musl.wrapperFrame c.args Musl.openDepth).1 (Musl.wrapperFrame c.args Musl.openDepth).2 →
    Apart c.mem p 8 (Musl.errnoSlotOf c.args c.mem) 4 → memLoad o.store p 64 = memLoad c.mem p 64
  fd : word o.values 0 = -1 ∨ (word o.values 0 = 3 ∧ Opened o.store inode)

set_option maxRecDepth 8192 in
theorem TimerReader.checkpointReopened (l : Launch) {c : Call} {o rs}
    (ready : (Musl.openSpec code).pre (c.args,c.mem) c.args c.mem)
    (post : (Musl.openSpec code).post (c.args,c.mem) o rs)
    (room : OpenEntry.KernelRoom c.mem (word c.args 7) false)
    (fs : c.mem.fileSystem = l.initial.external.fileSystem) (flags : word c.args 6 = 0)
    (apart : Apart c.mem (word c.args 7) 8 (Musl.wrapperFrame c.args Musl.openDepth).1
      (Musl.wrapperFrame c.args Musl.openDepth).2) :
    RawReopenFrame c o l.ports.model ∧ ∃ event, rs = [event] := by
  obtain ⟨t,task,ph,s,d,raw,k,cur,found,log,⟨before,elapsed,preStore⟩,pre,reply,wrap⟩ :=
    rawCheckpointOpenReturned l ready post room fs flags (fun r hr => List.mem_singleton.mp hr ▸ apart)
  change c.mem.current = some t at cur
  change c.mem.task? t = some task at found
  refine ⟨?_,(s,d),log⟩
  obtain ⟨⟨task',ph',after',found',last,retStore⟩,loads⟩ := wrap.2.2.2.2
  have mem := Fopen.memory reply
  have concrete : Memory.space k = Memory.space c.mem :=
    (congrArg (fun x => x.getD {}) mem.2.2.2.2.2).trans (pre.space (fun _ => rfl))
  have kernel : k.fileSystem = s.external.fileSystem ∧ k.hostFacts.settings = s.external.hostFacts.settings := by
    rcases reply with ⟨_,_,rfl⟩ | ⟨_,_,_,_,_,rfl⟩ <;> exact ⟨rfl,rfl⟩
  have curK : k.current = some t := by rw [mem.1,preStore]; exact elapsed.memory.2.2.1.trans cur
  have filesystem : o.store.fileSystem = c.mem.fileSystem := by
    rw [retStore]; apply (expiredFileFrame last).1.trans
    change k.fileSystem = c.mem.fileSystem
    rw [kernel.1,preStore]
    exact (expiredFileFrame elapsed).1
  refine ⟨filesystem,timerOpenSys pre reply wrap.2.2.2.2 cur filesystem post.2,?_,
    (wrap.2.2.2.2.space (fun _ => rfl)).trans concrete,congrArg (Value.get 64) wrap.2.1,wrap.2.2.1,?_,?_⟩
  · rw [retStore]; apply (congrArg KernelData.HostFacts.settings (expiredFileFrame last).2.1).trans
    change k.hostFacts.settings = c.mem.hostFacts.settings
    rw [kernel.2,preStore]
    exact congrArg KernelData.HostFacts.settings (expiredFileFrame elapsed).2.1
  · intro p low frame errno
    apply Eq.trans (loads p low ?_)
    · exact (Musl.memLoad_of_memory mem.2.2.2.2.2 mem.2.2.2.1 p 64).trans
        (pre.2 p low (fun r hr => List.mem_singleton.mp hr ▸ frame))
    intro r member
    rcases List.mem_cons.mp member with rfl | h
    · exact Apart.of_space' concrete frame
    unfold Musl.errnoWrites at h
    split at h
    · obtain rfl := List.mem_singleton.mp h; exact Apart.of_space' concrete errno
    · cases h
  · by_cases bad : Musl.ErrorResult (Musl.openResult raw)
    · exact .inl (congrArg (Value.get 64) ((ite_eq_left bad).mp wrap.1).1)
    · have current : c.mem.currentTask? = some task := by simp [KernelData.currentTask?,cur,found]
      have atPhase : (c.mem.setTask t {task with phase := ph}).currentTask? = some {task with phase := ph} := by
        simp [KernelData.currentTask?,cur,task?_setTask]
      have tbl : s.external.currentFileTable? = some room.table := by
        rw [preStore]; apply (expiredSelection elapsed).1.trans
        have tblEq : (c.mem.setTask t {task with phase := ph}).currentFileTable? = c.mem.currentFileTable? := by
          simp only [KernelData.currentFileTable?,atPhase,current,Option.bind_some]; rfl
        exact tblEq.trans room.descriptors
      have opened := opened_of_returned reply (fun err => bad (by rwa [openResult_of_error err])) tbl
      have rawFd : raw = 3 := by
        rcases reply with ⟨e,rfl,_⟩ | ⟨rfl,_⟩
        · exact (bad (by rw [openResult_of_error (Musl.errorResult_result e)]; exact Musl.errorResult_result e)).elim
        · rfl
      refine .inr ⟨(congrArg (Value.get 64) ((ite_eq_right bad).mp wrap.1)).trans (by rw [rawFd]; rfl),?_⟩
      rw [retStore]; exact ((opened.setTask curK found' ph').timers last).backing _

end ProvableZdr.Llama2c.ReadCheckpoint
