import ProvableZdr.Gate.Proof.Machine.Extra.ChildSignalRow
import ProvableZdr.Gate.Proof.Machine.Extra.ChildRun
import ProvableZdr.Gate.Proof.Machine.Extra.ChildCredentialRet
import ProvableZdr.Gate.Proof.Machine.Extra.ChildLimitArgs
import ProvableZdr.Gate.Proof.Machine.Extra.ChildCredentials

namespace ProvableZdr.Gate.Proof.Extra.ChildTrack
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs

/-- A pending post-dup call selects its physical return address and the
third descriptor stage. The saved dup number excludes a misclassified dup2. -/
theorem pending_post {s : KernelState} {tid p j} (svc : ChildService) (post : svc.region = .post)
    (held : Holds rules tid p (.setup j) s) (dup : DupNumber s tid) (call : KernelData.PendingSyscall s.external tid)
    (nr : (Engine.syscallNumber call.entry.context).toNat = svc.wrapper.nr) :
    j = 3 ∧ call.entry.returnPoint.rip.toNat = svc.wrapper.sys + 2 ∧
      ∃ ret ∈ postPcs, taskBytes s tid (call.entry.context.get .rsp).toNat (leBytes 8 ret) := by
  let r : Resume := ⟨true,call.entry.returnPoint.rip.toNat,call.entry.context⟩
  have saved : taskResume? s tid = some r :=
    (privconst% ProvableZdr.Gate.Proof.Machine.ExtraDefs ProvableZdr.Gate.Proof.Extra.resume_of_pending) call
  rcases held.1.1 r saved with ⟨bad,_⟩ | ⟨_,k,_,ip,_⟩ | ⟨stage,region⟩
  · cases bad
  · have number := dup r saved (.inr ⟨rfl,ip⟩)
    change (call.entry.context.get .rax).toNat = 33 at number
    have isDup : (Engine.syscallNumber call.entry.context).toNat = 33 := by
      simp [Engine.syscallNumber,BitVec.toNat_setWidth,number]
    exact (by cases svc <;> decide +kernel : svc.wrapper.nr ≠ 33) (nr.symm.trans isDup) |>.elim
  · rcases region with ⟨bad,_⟩ | ⟨w,member,ret,inBody,word,⟨bad,_⟩ | ⟨_,ip,which⟩⟩
    · cases bad
    · cases bad
    · have n : ((call.entry.context.get .rax).setWidth 32).toNat = svc.wrapper.nr := by
        simpa only [Engine.syscallNumber,BitVec.toNat_setWidth_of_le (by decide : 32 ≤ 64)] using nr
      have unique : ∀ w ∈ postWrappers, w.nr = svc.wrapper.nr → w.sys = svc.wrapper.sys := by cases svc <;> decide +kernel
      have ww := unique w member (which.symm.trans n)
      exact ⟨Fin.ext stage,by rw [← ww]; exact ip,ret,inBody,word⟩

/-- Reinstall a returning post-dup wrapper after a handler that preserved
the child's resources. Preserve the actual caller word and the signed result. -/
private theorem resumed_post {s : KernelState} {k : KernelData} {tid p ret}
    (svc : ChildService) (post : svc.region = .post) (old : Holds rules tid p (.setup 3) s)
    (call : KernelData.PendingSyscall s.external tid) (caller : KernelData.PendingSyscall k tid)
    (frame : ReturnFrame s.external k) (value : BitVec 64)
    (ip : call.entry.returnPoint.rip.toNat = svc.wrapper.sys + 2) (member : ret ∈ postPcs)
    (stack : taskBytes s tid (call.entry.context.get .rsp).toNat (leBytes 8 ret)) :
    let m := Engine.resumeSyscall {s with external := k} caller (Engine.returnFromSyscall caller.entry value)
    Holds rules tid p (.setup 3) m ∧ m.RIP.toNat = svc.wrapper.sys + 2 ∧
      taskBytes m tid ((Machine.ThreadContext.capture m).get .rsp).toNat (leBytes 8 ret) ∧
      (Machine.ThreadContext.capture m).get .rax = value := by
  let m := Engine.resumeSyscall {s with external := k} caller (Engine.returnFromSyscall caller.entry value)
  let r : Resume := ⟨true,call.entry.returnPoint.rip.toNat,call.entry.context⟩
  have saved : taskResume? s tid = some r :=
    (privconst% ProvableZdr.Gate.Proof.Machine.ExtraDefs ProvableZdr.Gate.Proof.Extra.resume_of_pending) call
  obtain ⟨_,found,issued⟩ := pendingSyscall_lookup call
  obtain ⟨sel,got,phase⟩ := pendingSyscall_lookup caller
  obtain ⟨raw,look,eq⟩ := frame.row found
  cases Option.some.inj (got.symm.trans look)
  have entry : caller.entry = call.entry :=
    Task.Phase.syscall.inj ((phase.symm.trans (congrArg ReturnTask.phase eq)).trans issued)
  let task := {caller.task with phase := .user}
  have liveTask : m.external.task? tid = some task := by simp [m,task,Engine.resumeSyscall,task?_setTask]
  have current : m.external.current = some tid := sel
  have liveAt : taskResume? m tid = some (live m) := by simp [taskResume?,liveTask,task,current,live,Machine.ThreadContext.capture]
  have retPc : m.RIP.toNat = svc.wrapper.sys + 2 := by change caller.entry.returnPoint.rip.toNat = _; rw [entry,ip]
  have sp : (Machine.ThreadContext.capture m).get .rsp = call.entry.context.get .rsp := by
    change (caller.entry.context.set .rax value).get .rsp = _
    rw [entry]
    simp only [Machine.ThreadContext.set,Machine.ThreadContext.get]
    apply Vector.getElem_set_ne
    decide
  have bytes : ∀ a, taskByte m tid a = taskByte s tid a := by
    intro a
    have mid := frame.taskByte (u := {s with external := k}) (a := a) found
    refine Eq.trans ?_ mid
    simp only [taskByte,liveTask,got,Option.bind_eq_bind,Option.bind_some]
    rfl
  have word : taskBytes m tid ((Machine.ThreadContext.capture m).get .rsp).toNat (leBytes 8 ret) := by
    rw [sp]
    exact fun i hi => (bytes _).trans (stack i hi)
  have pos : Position m tid p (.setup 3) := by
    intro v hv
    cases Option.some.inj (liveAt.symm.trans hv)
    have wrapped : svc.wrapper ∈ postWrappers := by simpa only [post,WrapperRegion.wrappers] using svc.member
    have inside : svc.wrapper.sys + 2 ∈ svc.wrapper.pcs := by cases svc <;> decide +kernel
    exact .inr (.inr ⟨rfl,.inr ⟨svc.wrapper,wrapped,ret,member,word,.inl ⟨rfl,by change m.RIP.toNat ∈ _; rw [retPc]; exact inside⟩⟩⟩)
  obtain ⟨tab,c⟩ := frame.resources (u := {s with external := k}) (old.2 r saved).1 (SetupChannels.of_row old.2 saved)
  obtain ⟨tab',c'⟩ := resumed_channels (v := value) caller tab c
  refine ⟨⟨⟨pos,?_⟩,?_⟩,retPc,word,Contracts.Attempt.complete_rax _ _⟩
  · intro _ t e w ht block
    cases Option.some.inj (liveTask.symm.trans ht)
    cases block
  · intro v hv
    exact ⟨tab',(pos v hv).imp_right (fun h => h.imp_right Or.inl),c'.cwd,c'.input,c'.output,c'.status,c'.flag⟩

/-- Complete a returning post-dup syscall using its incoming physical caller
word, retaining the signed observation through delivery or staging an exit. -/
theorem post_reply {s u : KernelState} {tid p ret answers es} (svc : ChildService) (family : svc.region = .post) (mi : MachineInv s)
    (held : Holds rules tid p (.setup 3) s) {call : KernelData.PendingSyscall s.external tid}
    (pending : s.external.pendingSyscall? tid = some call) (number : (Engine.syscallNumber call.entry.context).toNat = svc.wrapper.nr)
    (ip : call.entry.returnPoint.rip.toNat = svc.wrapper.sys + 2) (mem : ret ∈ postPcs)
    (word : taskBytes s tid (call.entry.context.get .rsp).toNat (leBytes 8 ret))
    (handler : ∀ {r}, Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r →
      ∃ v, r.outcome = .returns v ∧ ReturnFrame s.external r.kernel ∧ Files.DeliveryReady r.kernel ∧ Procs.TaskLeaders r.kernel)
    (step : Engine.step P s (.reply answers) = .next u es) :
    ((∃ v : BitVec 64, Holds rules tid p (.setup 3) u ∧
      u.RIP.toNat = svc.wrapper.sys + 2 ∧ taskResume? u tid = some (live u) ∧
      taskBytes s tid (call.entry.context.get .rsp).toNat (leBytes 8 (ret)) ∧
      taskBytes u tid ((Machine.ThreadContext.capture u).get .rsp).toNat (leBytes 8 (ret)) ∧
      (Machine.ThreadContext.capture u).get .rax = v ∧
      (Edge.mk s (.reply answers) u es).call = some ⟨tid,svc.wrapper.nr,Engine.syscallArguments call.entry.context,some v.toInt⟩) ∨
      (Holds rules tid p .killed u ∧ ExitingAfterSignal u.external tid)) := by
  have allow : Engine.seccompVerdict s.external call = .allow := by
    simp [Engine.seccompVerdict,mi.seccomp tid call.task (Option.get_mem call.present)]
  simp only [Engine.step,call.selected,Option.isNone_some,Bool.false_and,Bool.false_eq_true,ite_false,pending,
    Engine.replySyscall,allow] at step
  cases run : Syscalls.execute s.external (Engine.syscallNumber call.entry.context) (Engine.syscallArguments call.entry.context)
      answers (Engine.cpuInfo P) with
  | error stop => rw [run] at step; cases stop <;> contradiction
  | ok r =>
    rw [run] at step
    obtain ⟨v,out,frame,rawReady,rawLeaders⟩ := handler run
    obtain ⟨caller,delivered⟩ := returning_delivery out step
    let m := Engine.resumeSyscall {s with external := r.kernel} caller (Engine.returnFromSyscall caller.entry v)
    obtain ⟨target,retPc,slot,rax⟩ := resumed_post svc family held call caller frame v ip mem word
    obtain ⟨ready,leaders⟩ := resume_ready (s := s) caller (Engine.returnFromSyscall caller.entry v) rawReady rawLeaders
    let t := {caller.task with phase := .user}
    have found : m.external.task? tid = some t := by simp [m,t,Engine.resumeSyscall,task?_setTask]
    have selected : m.external.current = some tid := caller.selected
    obtain ⟨task,h,eq⟩ := frame.row (pendingSyscall_lookup call).2.1
    cases Option.some.inj ((pendingSyscall_lookup caller).2.1.symm.trans h)
    have flag : t.rseqNotify = false := (congrArg ReturnTask.rseqNotify eq).trans
      (mi.childCalls.refresh mi.procs.choose_spec.tasks (pendingSyscall_lookup call).2.1)
    rcases signal_return ready leaders found rfl flag delivered with ⟨last,ctx,_⟩ | dead
    · obtain ⟨after,hit,same⟩ := last.row found
      have user : after.phase = .user := congrArg ReturnTask.phase same
      have finalIP : u.RIP.toNat = svc.wrapper.sys + 2 := (congrArg (fun c : Machine.ThreadContext => c.RIP.toNat) ctx).trans retPc
      have current : u.external.current = some tid := last.current.trans selected
      have finalAx : (Machine.ThreadContext.capture u).get .rax = v := (congrArg (fun c : Machine.ThreadContext => c.get .rax) ctx).trans rax
      refine .inl ⟨v,last.userSetup ctx target found rfl selected,finalIP,?_,word,?_,finalAx,?_⟩
      · simp [taskResume?,hit,user,current,live,Machine.ThreadContext.capture]
      · rw [ctx]
        exact fun i hi => (last.taskByte found).trans (slot i hi)
      · simp [Edge.call,call.selected,pending,hit,user,finalAx,number]
    · exact .inr ⟨dead.holds,dead⟩

end ProvableZdr.Gate.Proof.Extra.ChildTrack
