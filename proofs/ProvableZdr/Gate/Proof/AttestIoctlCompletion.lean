import ProvableZdr.Gate.Proof.AttestSubmission
import ProvableZdr.Gate.Contracts.Receive.ReqEndPrelude
import ProvableZdr.Gate.Proof.AttestIoctlEmission
import ProvableZdr.Gate.Proof.AttestDrawCompletion
import ProvableZdr.Gate.Proof.Machine.ChildIoctl
import ProvableZdr.Gate.Proof.ProcFrames
import ProvableZdr.Gate.Contracts.CallSetup.KernelReplyTargets

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUserProofs Contracts.Wire CallSetup

/-- The restart-code completion ends in one of two gaps, never a step. -/
private theorem ite_gap_ne_next {c : Prop} [Decidable c] {a b u es} :
    (if c then Step.Result.gap a else Step.Result.gap b) ≠ Step.Result.next u es := by
  split <;> exact fun h => by cases h

/-- All accepted raw ioctl replies on PID 1's measured descriptor select
PID 1, including errors before and after the driver records a request. -/
theorem attest_ioctl_reply_selected {h s w u es answers} (inv : Invariant installed h s w) (mi : MachineInv s)
    (p : KernelData.PendingSyscall s.external pid1) (pending : s.external.pendingSyscall? pid1 = some p)
    (nr : Engine.syscallNumber p.entry.context = 16) (step : Engine.step P s (.reply answers) = .next u es) :
    Control.selected u ∧ u.RIP = 0x4000f8 := by
  let raw := Engine.syscallArguments p.entry.context
  obtain ⟨table,lookup,fd,named,target,_⟩ := attest_nsm_descriptor_projection mi.fds _ p nr rfl
  have site : NsmDescriptorAt raw s.external := ⟨table,fd,2,lookup,named.symm,target⟩
  have allow := inv.endpoint.pid1Process.seccomp p
  simp only [Engine.step,p.selected,Option.isNone_some,Bool.false_and,Bool.false_eq_true,ite_false,
    pending,Engine.replySyscall,allow,nr] at step
  change (match Syscalls.execute s.external 16 raw answers (Engine.cpuInfo P) with
    | .error why => Step.Result.ofStop (Gap.syscall 16) why | .ok out => Engine.completeSyscall P s pid1 out) = _ at step
  cases ran : Syscalls.execute s.external 16 raw answers (Engine.cpuInfo P) with
  | error err =>
    rw [ran] at step
    cases err <;> contradiction
  | ok out =>
    have done_ : Engine.completeSyscall P s pid1 out = .next u es := by simpa only [ran] using step
    obtain ⟨signals,value,returned⟩ := nsm_dispatch site ran
    cases hit : out.kernel.pendingSyscall? pid1 with
    | none =>
      simp only [Engine.completeSyscall,returned,Rseq.guardTransition] at done_
      split at done_
      · split at done_
        · first | contradiction | exact (ite_gap_ne_next done_).elim
        · simp [hit] at done_
      · contradiction
    | some q =>
      have before : s.external.task? pid1 = some p.task := Option.get_mem p.present
      have after : out.kernel.task? pid1 = some q.task := Option.get_mem q.present
      have same : taskSignalView q.task = taskSignalView p.task := by simpa [before,after] using signals.tasks pid1
      have equal := congrArg (fun row => row.2.2.2.1 ||
        !(row.2.2.1.filter fun info => !Signal.member row.2.2.2.2 info.number).isEmpty) same
      have quiet := (show q.task.signalPending = p.task.signalPending from equal).trans
        (inv.endpoint.pid1Quiet.not_pending before)
      have targetSite : Transfers.IoctlSite (raw.arg1.setWidth 32).toNat s.external := by
        intro tbl ent file atTable atEntry atFile
        obtain rfl := Option.some.inj (atTable.symm.trans lookup)
        have present := fd.descriptorPresent
        rw [named] at present
        obtain rfl := Option.some.inj (atEntry.symm.trans present)
        obtain rfl := Option.some.inj (atFile.symm.trans fd.openFilePresent)
        exact .inl ⟨2,target⟩
      obtain ⟨old,lookupOld,_,_,saved,_,_⟩ := (Handlers.ioctl targetSite ran).1.replied.tasks pid1 q.task after
      obtain rfl := Option.some.inj (lookupOld.symm.trans before)
      have phase := (Contracts.Attempt.ref_task p).2.1
      have actual := (saved q.entry (Contracts.Attempt.ref_task q).2.1).1
      have entry : q.entry = p.entry := Task.Phase.syscall.inj (actual.symm.trans phase)
      have measured : Coverage.MeasuredEntry p.entry := by
        first | exact mi.pid1Ctx.pending before phase | simpa only [phase] using mi.pid1Ctx p.task before
      obtain ⟨active,pc⟩ := returning_syscall_pc hit returned quiet done_
      exact ⟨active,pc.trans (entry ▸ attest_return_pc measured (nr := 16) (by rw [nr]; rfl) (.inl rfl))⟩

/-- Both attestation handlers return to the saved continuation of their own
SYSCALL row, including a reply whose result is an errno. -/
theorem attest_handler_return_pc {h s w u es answers c}
    (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.reply answers) = .next u es)
    (call : (Edge.mk s (.reply answers) u es).call = some c) (pid : c.tid = pid1)
    (which : c.nr = 16 ∨ c.nr = 318) :
    Control.selected u ∧ u.RIP = (if c.nr = 16 then 0x4000f8 else 0x400157) := by
  obtain ⟨p,hit,num,args,result⟩ := Contracts.Attempt.call_reply rfl call
  clear args result
  revert p hit num
  rw [pid]
  intro p hit num
  rcases which with ioctl | draw
  · simpa [ioctl] using attest_ioctl_reply_selected inv mi p hit (BitVec.toNat_inj.mp (num.symm.trans ioctl)) step
  · obtain ⟨active,pc,_⟩ := Receive.attest_draw_resume inv p hit (BitVec.toNat_inj.mp (num.symm.trans draw)) step
    obtain ⟨found,pending,_⟩ := Contracts.Attempt.ref_task p
    have measured : Coverage.MeasuredEntry p.entry := by
      first | exact mi.pid1Ctx.pending found pending | simpa only [pending] using mi.pid1Ctx p.task found
    exact ⟨active,pc.trans (attest_return_pc measured num.symm (.inr draw))⟩

/-- At the ATTEST site, every emitting ioctl is an initial reply. It grew
the log and returned to the measured ioctl wrapper. -/
theorem attest_ioctl_completion (issued : SavedEntryIssue) (machine : Receive.ReachedMachineInv)
    {h s w d u es c} (edge : AttestReturnEdge MachineInv h s w d u es c) (nr : c.nr = 16) :
    (∃ answers, d = .reply answers) ∧ Control.selected u ∧ u.RIP = 0x4000f8 ∧
      s.external.drivers.nsmRequests.size < u.external.drivers.nsmRequests.size := by
  have pid := attest_actor edge.site c.tid (call_actor edge.call)
  have called := edge.call
  have growth := attest_ioctl_emission_grows_log edge nr
  cases d with
  | reply answers =>
    obtain ⟨p,hit,number,args,result⟩ := Contracts.Attempt.call_reply rfl called
    clear args result
    revert p hit number
    rw [pid]
    intro p hit number
    have selected := attest_ioctl_reply_selected edge.inv edge.machine p hit
      (BitVec.toNat_inj.mp (number.symm.trans nr)) edge.step
    exact ⟨⟨answers,rfl⟩,selected.1,selected.2,growth⟩
  | resume tid answers =>
    obtain ⟨owner,t,entry,wait,found,blocked,number,_,_⟩ := Contracts.Attempt.call_resume rfl called
    have parent := owner.symm.trans pid
    exact (attest_excludes_blocked true issued
      (fun history p pending n step => (attest_ioctl_reply_selected history (machine history) p pending n step).1)
      edge.inv edge.machine (parent ▸ found) blocked (BitVec.toNat_inj.mp (number.symm.trans nr))).elim
  | _ => cases called

end ProvableZdr.Gate.Proof
