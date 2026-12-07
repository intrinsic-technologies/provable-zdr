import ProvableZdr.Gate.Proof.Sub.PostForkAttempts.ReadReply
import ProvableZdr.Gate.Proof.Sub.PostForkAttempts.RetryFrame
import ProvableZdr.Gate.Proof.Sub.PostForkAttempts.ReadSlot
import ProvableZdr.Gate.Proof.Machine.Extra.ReleaseTaskRows

namespace ProvableZdr.Gate.Proof.Sub.PostForkAttempts
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open Contracts Receive HandlerWalks Extra.KernelStop

/-- A successful retry copies exactly the reported prefix from the retained pipe.
Recording the return leaves another descriptor for that open file, so the subsequent
release also preserves the remaining pipe contents. -/
theorem scalarEffectRetry {h s w u es a c i q n id bs file}
    (input : ScalarInput h w ⟨s,.resume pid1 a,u,es⟩ i q c n id bs)
    (atFile : (Edge.mk s (.resume pid1 a) u es).callFile c = some file) (target : file.target = .pipe id) :
    ReadEffect s u id bs := by
  have inv := input.invariant
  have cs := input.cs
  obtain ⟨_,task,entry,wait,found,phase,number,args,observed⟩ := Attempt.call_resume
    (e := ⟨s,.resume pid1 a,u,es⟩) rfl cs.call
  have held : ∃ fd, wait.references.head? = some fd ∧ s.external.openFiles.openFiles.get? fd = some file := by
    simpa [Edge.callFile,found,Task.heldWait,phase,Option.bind_eq_some_iff] using atFile
  obtain ⟨fd,head,opened⟩ := held
  have atId : callFileId ⟨s,.resume pid1 a,u,es⟩ c = some fd := by simp [callFileId,found,Task.heldWait,phase,head]
  obtain ⟨en,addr,len,wit⟩ := readResume inv rfl cs input.nr rfl atFile target atId
  obtain ⟨other,otherAt,otherPh,_⟩ := wit.task
  cases Option.some.inj (found.symm.trans otherAt)
  cases phase.symm.trans otherPh
  have zero := number.symm.trans input.nr
  obtain ⟨_,buffer,bound,_⟩ := wit.matchesCall
  have address : c.args.arg2 = addr := args ▸ buffer.symm
  have span := readSpan inv found (.inr ⟨_,phase⟩) zero
  have subspan : ReadSpan addr.toNat len := buffer ▸ span.prefix bound
  have slot := scalarReadSlot inv found phase (BitVec.eq_of_toNat_eq zero)
  have before := inv.sourceFacts.extra.stop
  have kind : PipeReadWait fd (.pipeRead fd addr len) [⟨addr.toNat,len⟩] len := .scalar addr len
  obtain ⟨original,id',p,_,fileAt,pipe,live,_,_,_,home,_,_,_⟩ :=
    pipe_read_inputs inv inv.machineInv before found phase kind KernelFrame.Grows.refl
  cases Option.some.inj (opened.symm.trans fileAt)
  cases OpenTarget.pipe.inj (pipe.symm.trans target)
  obtain ⟨start,mid,out,committed,notes,kernel,body,heldMid,record,release⟩ :=
    scalarRetryFrame inv input.step found phase subspan
  have tasks := Extra.KernelStop.tasks_after_release release
  have stop (v : BitVec 64) (r : out = .returns v) (saved : SyscallEntry) (t : Task)
      (done_ : committed = mid.kernel.setTask pid1 (Resume.returnedTask t saved (.pipeRead fd addr len) v)) :
      ReadEffect s u id bs := by
    have atU : u.external.task? pid1 = some (Resume.returnedTask t saved (.pipeRead fd addr len) v) := by
      change u.external.tasks.get? pid1 = _
      rw [tasks]
      change committed.task? pid1 = _
      rw [done_,task?_setTask]
      simp
    have val : v.toInt = n := by
      have now := observed.symm.trans input.result
      cases code : Errno.restartCode? v with
      | some code => simp [Attempt.callValue,atU,Resume.returnedTask,code] at now
      | none => simpa [Attempt.callValue,atU,Resume.returnedTask,code,Attempt.complete_rax] using now
    obtain ⟨openedAt,pipeId,atStart,kindAt,pass⟩ := pipe_from_run body
    have sameFile : start.kernel.openFiles.openFiles.get? fd = some file := by rw [kernel]; exact opened
    cases Option.some.inj (sameFile.symm.trans atStart)
    cases OpenTarget.pipe.inj (kindAt.symm.trans target)
    rw [r] at pass
    have atPipe : start.kernel.pipe? id = some p := by rw [kernel]; exact live
    have current : start.kernel.currentTask? = some {task with phase := .syscall entry} := by
      rw [kernel]; change (pipeCaller s.external task entry).task? pid1 = _
      simp [pipeCaller,task?_setTask]
    have bound' : len ≤ Syscalls.Files.maxRwCount := (Nat.zero_add len) ▸
      (before.blocked _ _ _ _ found phase (.inl rfl)).1.1
    have short : len < 2^63 := Nat.lt_of_le_of_lt bound' (by decide)
    have priv : Control.PrivateWrites start.kernel := by
      rw [kernel]
      exact ⟨inv.endpoint.refined.machine.privateWrites.anonymous,inv.endpoint.refined.machine.privateWrites.disjoint⟩
    have pages : ∀ sp, start.kernel.space? ⟨0⟩ = some sp → Control.BackingPages sp start.kernel.backing.nextPage := by
      rw [kernel]; exact inv.endpoint.refined.machine.backingPages
    have physical := pipePass atPipe short subspan.1 (val ▸ input.read.result) current home priv pages pass
    let final := {committed with current := Resume.restoredSelection s.external committed out}
    have tables : final.fileTables = s.external.fileTables := by
      change committed.fileTables = _
      rw [done_]; exact physical.descriptors.trans (kernel ▸ rfl)
    obtain ⟨tableId,tbl,d,ent,atTbl,entAt,key⟩ := slot
    have tblFinal : final.fileTable? tableId = some tbl := by simpa only [KernelData.fileTable?,tables] using atTbl
    have retained : final.openFileHeld fd = true := key ▸ TwoProcessFrame.held_of_descriptor final tblFinal entAt
    have empty : (Wait.pipeRead fd addr len).releaseOrder final.openFileHeld = [] := by
      simp [Wait.releaseOrder,Wait.references,retained]
    change final.releaseOpenFilesChecked _ = .ok (u.external,notes) at release
    rw [empty] at release
    have endK : u.external = final := (congrArg Prod.fst (Except.ok.inj release)).symm
    have same : u.external.pipes = mid.kernel.pipes ∧ u.external.spaces = mid.kernel.spaces ∧
        u.external.backing = mid.kernel.backing := by rw [endK]; simp only [final,done_]; exact ⟨rfl,rfl,rfl⟩
    apply PipeResult.observe input val (address ▸ physical) (kernel ▸ rfl) same.1 atU
      (resume_home inv inv.machineInv input.step _ atU) same.2.1 same.2.2
  cases record with
  | returns tid t v sel lookup =>
    cases Option.some.inj (heldMid.current.symm.trans sel)
    exact stop v rfl _ t rfl
  | blocked t en reason row parked =>
    have row' : mid.kernel.task? pid1 = some t := by simpa [KernelData.currentTask?,heldMid.current] using row
    have atU : u.external.task? pid1 = some t := by
      change u.external.tasks.get? pid1 = _
      rw [tasks]
      exact row'
    have now := observed.symm.trans input.result
    simp [Attempt.callValue,atU,parked] at now
  | exits =>
    rcases pipe_resume_shape _ _ _ body with ⟨_,eq⟩ | eq <;> cases eq

theorem outputReadRetry {h s w u es a c i q n id bs file}
    (input : OutputInput h w ⟨s,.resume pid1 a,u,es⟩ i q c n id bs)
    (atFile : (Edge.mk s (.resume pid1 a) u es).callFile c = some file) (target : file.target = .pipe id) :
    Llama2c.pipeBytes s id = bs.toList ++ Llama2c.pipeBytes u id ∧
      (bs.size = 0 → Llama2c.pipeBytes u id = []) := by
  have effect := scalarEffectRetry input.scalar atFile target
  exact ⟨effect.consume,effect.eof⟩

theorem scalarReadEffect {h w e i q c n id bs} (input : ScalarInput h w e i q c n id bs) :
    ReadEffect e.before e.after id bs := by
  obtain ⟨s,d,u,es⟩ := e
  obtain ⟨f,seen,target⟩ := input.read.file
  have call := input.cs.call
  cases d with
  | reply a => exact (scalarEffectReply input seen target).2
  | resume t a =>
    have who := (Attempt.call_resume rfl call).1
    cases who.symm.trans input.cs.tid
    exact scalarEffectRetry input seen target
  | _ => cases call

/-- Both decisions that report a successful scalar read remove exactly the bytes
observed in PID 1's buffer. -/
theorem outputReadCopy : OutputReadCopy := by
  intro h w e i q c n id bs input
  obtain ⟨s,d,u,es⟩ := e
  obtain ⟨f,seen,target⟩ := input.read.file
  have call := input.cs.call
  cases d with
  | reply a => exact (outputReadReply input seen target).2
  | resume t a =>
    have who := (Attempt.call_resume rfl call).1
    cases who.symm.trans input.cs.tid
    exact outputReadRetry input seen target
  | _ => cases call

end ProvableZdr.Gate.Proof.Sub.PostForkAttempts
