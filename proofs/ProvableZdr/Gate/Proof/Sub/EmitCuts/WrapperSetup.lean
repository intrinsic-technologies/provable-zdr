/- Copy of `Sub/HandlerWalks/WrapperReady.lean` without its
   `HandlerWalks.PeerKernel` import, which reaches `Release.lean`; the cleanup wiring is called from
   `Release.lean`. -/
import ProvableZdr.Gate.Contracts.Wire.WritePendingDelay
import ProvableZdr.Gate.Contracts.Wire.WriteReplySelection
import ProvableZdr.Gate.Contracts.Receive.WrapperReplyKernel
import ProvableZdr.Gate.Contracts.Reply.SavedEntryIssue
import ProvableZdr.Gate.Contracts.Launch.ForkReply
import ProvableZdr.Gate.Proof.Machine.Fields.Pid1
import ProvableZdr.Gate.Proof.Machine.ChildResume
import ProvableZdr.Gate.Proof.Machine.Pid1Phase

namespace ProvableZdr.Gate.Proof.Sub.EmitCuts.WrapperSetup
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Machine
open X86 X86Proofs X86.UserProcess
open Contracts Contracts.Wire Contracts.Reply CallSetup

/-- A reply to any task clears the selected pending syscall. This only uses the
kernel's completion and delivery facts, including when the child is starting a thread. -/
private theorem reply_clears_pending {h s w u es answers entry} (inv : Invariant installed h s w)
    (mi : MachineInv s) (step : Engine.step P s (.reply answers) = .next u es) :
    ¬SelectedPending u.external pid1 entry := by
  have cleared {tid r} (frame : Coverage.Handled s r) (done_ : Engine.completeSyscall P s tid r = .next u es) :=
    complete_clears_selected_pending (tid := pid1) (entry := entry) frame.2.1 frame.2.2 done_
  rcases Coverage.reply_cases mi.seccomp step with ⟨_,_,got,_⟩ | ⟨t,cur,handled | exiting | executing | starting⟩
  · obtain ⟨_,facts⟩ := mi.procs
    simp [KernelData.notifyParent,facts.noNotification] at got
  · obtain ⟨_,_,found,ran,finish⟩ := handled
    exact cleared (Pid1Phase.handler_kept inv mi found ran).1 finish
  · obtain ⟨_,_,_,found,phase,ran,finish⟩ := exiting
    exact cleared (Pid1Phase.exit_kept inv mi cur found phase ran).1 finish
  · obtain ⟨_,_,found,phase,ran,finish⟩ := executing
    exact cleared (Pid1Phase.exec_kept inv mi cur found phase ran) finish
  · obtain ⟨task,ctx,addr,r,found,phase,run,delivered⟩ := starting
    obtain ⟨rows,live⟩ := (Walk.run_action (Walk.cloneStart addr) run).started t
    intro pending
    have ready := Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions
    have back := (privconst% ProvableZdr.Gate.Contracts.Wire.WriteReplySelection
      ProvableZdr.Gate.Contracts.Wire.pending_before_replied) (ChildKept.default_delivery (live ready) delivered).replied pending
    obtain ⟨prev,old,lookup,was⟩ := (privconst% ProvableZdr.Gate.Contracts.Wire.WriteReplySelection
      ProvableZdr.Gate.Contracts.Wire.pending_before_replied) rows back
    cases Option.some.inj (prev.symm.trans cur)
    cases Option.some.inj (lookup.symm.trans found)
    rw [phase] at was
    cases was

private theorem current_before_retry {h s w u es tid answers entry} (_inv : Invariant installed h s w)
    (mi : MachineInv s) (step : Engine.step P s (.resume tid answers) = .next u es)
    (pending : SelectedPending u.external pid1 entry) : s.external.current = some pid1 := by
  obtain ⟨r,ran,rfl⟩ := Resume.resume_cases step
  obtain ⟨_,facts⟩ := mi.procs
  obtain ⟨_,_,_,_,_,_,kept⟩ := Resume.resume_rows
    (Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions) mi.sockets (facts.waits tid) ran
  exact kept.current _ pending.1

/-- Reconstruct the issue that created this pending entry, then follow the unchanged
processor through its first reply. Every possible return value has the issuing thread's
user controls and flags, even when a different task could have run earlier in the history. -/
theorem ready_at_pending_at {h s w} (inv : Invariant installed h s w)
    (machines : ∀ e ∈ h, MachineInv e.before)
    (p : KernelData.PendingSyscall s.external pid1) :
    VM.SyscallSetup s ∧ ∀ v k, ReadyToStepAt 0 true (VM.returned s p.entry v k) := by
  obtain ⟨found,ph,cur⟩ := Contracts.Attempt.ref_task p
  obtain ⟨pre,issue,delay,span⟩ := entry_interval inv.reached ⟨p.task,found,.inl ph⟩
  obtain ⟨w0,arch⟩ := inv.prefix pre.length issue (by simp [span.split])
  have src : Invariant installed pre issue.before w0 := by simpa [span.split] using arch
  obtain ⟨pc,atIssue,_⟩ := span.issuedSaved src (machines issue (by simp [span.split]))
  obtain ⟨i,dec,sel,_⟩ := parentInstruction_source atIssue
  have ran := span.step
  rw [dec] at ran
  have measured : issue.before.RIP ∈ syscallPCs := by
    rcases Census.pid1_run_row_or_syscall src sel ran with row | ⟨_,_,_,_,issued⟩
    · obtain ⟨held,hit,phase⟩ := span.after
      exact (span.before ⟨held,row.task ▸ hit,phase⟩).elim
    · exact issued.site
  obtain ⟨bytes,bounds,place,lo,hi,single,_⟩ := of_decide_eq_true
    (show decide _ = true from List.all_eq_true.mp (privconst% ProvableZdr.Gate.Contracts.CallSetup.SyscallTransfers
      ProvableZdr.Gate.Proof.CallSetup.checked) issue.before.RIP measured)
  have mach := src.endpoint.refined.machine
  obtain ⟨ref,_,_⟩ := mach.user sel
  have task := TaskAt.lookup ref.toTaskAt
  have code := mach.fetch sel (Lift.codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
    (by simp [Img.sections]) _ 2 bytes (by decide) bounds place)
  obtain ⟨fetch,small⟩ := codeAt_of_codeIn code (by decide) (by decide)
  have setup := mach.syscall sel
  have allReady := (mach.gateAt sel lo hi).ready single
  have expected := Syscall.engineStep_syscall issue.before pid1 ref.task i sel.1 task
    (Procs.user_of_isUser ref.user) ref.spacePresent (allReady i) setup.lstar setup.sce fetch small
  have eq := (Step.Result.next.inj (ran.symm.trans expected)).1
  let ent := Syscall.entryOf (attemptState issue.before i.bits)
  let waiting := {ref.task with phase := Task.Phase.syscall ent}
  have was : issue.after.external.task? pid1 = some waiting := by
    rw [eq]; simp [Syscall.pending,task?_setTask,waiting,ent,Syscall.entryOf]
  obtain ⟨t,tFound,saved | ⟨_,blocked⟩⟩ := span.after
  case inr => cases Option.some.inj (was.symm.trans tFound); cases blocked
  cases Option.some.inj (was.symm.trans tFound)
  have entry : p.entry = ent := (Task.Phase.syscall.inj saved).symm
  have first := pending_interval_first_reply_at (X := fun _ z => MachineInv z) inv span ⟨cur,p.task,found,ph⟩
    (fun {pre e tail} split => machines e (by simp [split])) (fun _ mi => mi)
    (fun prior _ mi ran => reply_clears_pending prior mi ran)
    (fun prior _ mi ran => current_before_retry prior mi ran)
  have reached := inv.reached
  rw [span.split] at reached
  obtain ⟨_,path⟩ := last_segment (e := issue) reached
  have cpuEq := (privconst% ProvableZdr.Gate.Contracts.Receive.WrapperReplyKernel
    ProvableZdr.Gate.Proof.Receive.pending_path_cpu_eq) path (eq ▸ sel.1) was (entry := ent) rfl first
  have atStart : ReadyToStepAt 0 true issue.before := allReady {}
  have processor : VM.ProcessorReady s := by
    have keep : VM.ProcessorReady {issue.after with external := s.external} := by
      rw [eq]
      exact (VM.processorReady_afterSyscall (VM.ReadyToStepAt.processor atStart) i.bits).external _
    exact cpuEq ▸ keep
  constructor
  · constructor
    · calc s.IA32_LSTAR = issue.after.IA32_LSTAR := by
             have same := congrArg (fun z : KernelState => z.IA32_LSTAR) cpuEq
             exact same
           _ = _ := eq ▸ setup.lstar
    · calc s.IA32_EFER.SCE = issue.after.IA32_EFER.SCE := by
             have same := congrArg (fun z : KernelState => z.IA32_EFER.SCE) cpuEq
             exact same
           _ = _ := eq ▸ setup.sce
  · intro v k
    rw [entry]
    exact (privconst% ProvableZdr.Gate.Contracts.Receive.WrapperReplyKernel
      ProvableZdr.Gate.Proof.Receive.completed_ready_at) (atStart.attemptState i.bits) processor v k

/-- An observed PID-1 call leaving the parent selected is a returning reply. Resuming
the blocked parent leaves the CPU with its previous owner. -/
theorem wrapper_setup_at {h s w d u es c} (inv : Invariant installed h s w) (mi : MachineInv s)
    (machines : ∀ e ∈ h, MachineInv e.before)
    (step : Engine.step P s d = .next u es) (seen : (Edge.mk s d u es).call = some c)
    (who : c.tid = pid1) (active : Control.selected u) : VM.SyscallSetup u ∧ ReadyToStepAt 0 true u := by
  rcases Attempt.call_cases seen with ⟨a,dec,_⟩ | ⟨a,dec⟩
  · change d = .reply a at dec
    subst d
    obtain ⟨p,hit,_,_,_⟩ := Attempt.call_reply rfl seen
    revert p hit
    rw [who]
    intro p hit _ _
    obtain ⟨r,dispatch,finish⟩ := launch_reply_dispatch inv hit step
    have init := Fields.Pid1.replyHandler inv mi p hit dispatch
    obtain ⟨handled,noExec⟩ := Pid1Phase.handler_kept inv mi hit dispatch
    obtain ⟨v,ret⟩ : ∃ v, r.outcome = .returns v := by
      cases out : r.outcome with
      | returns v => exact ⟨_,rfl⟩
      | blocked => exact (by have bad := (completeSyscall_blocked out finish).2.2.symm.trans active.1; cases bad)
      | exits => exact (by have bad := (completeSyscall_exits out finish).2.2.symm.trans active.1; cases bad)
      | restores ctx fp => exact (init.kept _ _ out).elim
      | executes ent stack => exact (noExec rfl _ _ out).elim
    obtain ⟨caller,returned⟩ := Attempt.complete_returns ret (fun t row =>
      ⟨init.facts.quiet.not_pending row, (init.facts.settled t row).notify⟩) finish
    obtain ⟨old,atOld,kept⟩ := handled.1.saved caller.task (Option.get_mem caller.present)
    obtain ⟨orig,phase,_⟩ := Attempt.ref_task p
    cases Option.some.inj (orig.symm.trans atOld)
    obtain ⟨_,_,saved⟩ := pendingSyscall_lookup caller
    rw [phase,saved] at kept
    have sameEntry : caller.entry = p.entry := by
      rcases kept with same | ⟨_,impossible⟩
      · exact (Task.Phase.syscall.inj same).symm
      · cases impossible
    have atRet : u = VM.returned s p.entry v u.external := by
      rw [returned]
      change VM.returned s caller.entry v _ = _
      rw [sameEntry]; rfl
    obtain ⟨setup,ready⟩ := ready_at_pending_at inv machines p
    exact ⟨atRet ▸ (show VM.SyscallSetup (VM.returned s p.entry v u.external) from ⟨setup.lstar,setup.sce⟩),
      atRet ▸ ready v u.external⟩
  · change d = .resume c.tid a at dec
    rw [who] at dec
    subst d
    obtain ⟨r,run,rfl⟩ := Resume.resume_cases step
    obtain ⟨_,facts⟩ := mi.procs
    obtain ⟨_,_,_,_,_,off,kept⟩ := Resume.resume_rows
      (Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions) mi.sockets (facts.waits pid1) run
    exact (off (kept.current _ active.1)).elim

private theorem machines_on_prefix {h s w} (inv : Invariant installed h s w)
    (machine : ∀ {g z v}, Invariant installed g z v → MachineInv z) : ∀ e ∈ h, MachineInv e.before := by
  intro e mem
  obtain ⟨pre,tail,split⟩ := List.append_of_mem mem
  obtain ⟨_,prior⟩ := inv.prefix pre.length e (by simp [split])
  exact machine prior

theorem wrapper_setup {h s w d u es c} (inv : Invariant installed h s w) (mi : MachineInv s)
    (machine : ∀ {h s w}, Invariant installed h s w → MachineInv s)
    (step : Engine.step P s d = .next u es) (seen : (Edge.mk s d u es).call = some c)
    (who : c.tid = pid1) (active : Control.selected u) : VM.SyscallSetup u ∧ ReadyToStepAt 0 true u :=
  wrapper_setup_at inv mi (machines_on_prefix inv @machine) step seen who active

end ProvableZdr.Gate.Proof.Sub.EmitCuts.WrapperSetup
