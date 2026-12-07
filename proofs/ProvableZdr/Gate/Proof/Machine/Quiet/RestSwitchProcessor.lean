import ProvableZdr.Gate.Proof.Machine.Quiet.RestSwitchOrigin
import ProvableZdr.Gate.Proof.Pid1Prov.IssueSource
import ProvableZdr.Gate.Proof.Sub.ChildExecPath.ChildProcessor
import ProvableZdr.Gate.Contracts.Reply.SavedEntryIssue

namespace ProvableZdr.Gate.Proof.QuietRest
open Spec Spec.Gate LinuxUser LinuxUserProofs CallSetup Contracts.Reply Sub.ChildExecPath Sub.ParkedPid1

/-- A saved PID-1 syscall can return on another processor state. The issuing
instruction was a measured syscall, so the stored user controls are ready. -/
theorem restorable_entry {h s w task entry} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (found : s.external.task? pid1 = some task)
    (carried : Coverage.Carries task.phase entry) (value : BitVec 64) :
    RestorableContext (entry.complete value) := by
  have saved : SavedEntry s entry := by
    refine ⟨task,found,?_⟩
    rcases carried with pending | blocked | ⟨code,intr⟩
    · exact .inl pending
    · exact .inr blocked
    · exact (src.machine.pid1Ctx.not_interrupted found intr).elim
  obtain ⟨pre,issue,delay,span⟩ := entry_interval inv.reached saved
  obtain ⟨v, prior⟩ := inv.prefix pre.length issue (by simp [span.split])
  have archive : Invariant installed pre issue.before v := by simpa [span.split] using prior
  obtain ⟨_,atIssue,_⟩ := span.issuedSaved archive ((src.earlier span.split).machine)
  obtain ⟨i,dec,sel,_⟩ := parentInstruction_source atIssue
  have ran := span.step
  rw [dec] at ran
  have site : issue.before.RIP ∈ syscallPCs := by
    rcases Census.pid1_run_row_or_syscall archive sel ran with row | ⟨_,_,_,_,issued⟩
    · obtain ⟨held,hit,phase⟩ := span.after
      exact (span.before ⟨held,row.task ▸ hit,phase⟩).elim
    · exact issued.site
  obtain ⟨task0,_,pending,_⟩ := Pid1Prov.measuredSyscall_pending archive sel site ran
  let en := Syscall.entryOf (attemptState issue.before i.bits)
  have row : issue.after.external.task? pid1 = some {task0 with phase := .syscall en} := by
    rw [pending]
    simp [Syscall.pending,task?_setTask,en,Syscall.entryOf]
  obtain ⟨t,hit,phase⟩ := span.after
  cases Option.some.inj (row.symm.trans hit)
  rcases phase with ph | ⟨_,ph⟩
  · have eq : en = entry := Task.Phase.syscall.inj ph
    rw [← eq]
    have checked := List.all_eq_true.mp (privconst% ProvableZdr.Gate.Contracts.CallSetup.SyscallTransfers
      ProvableZdr.Gate.Proof.CallSetup.checked) _ site
    obtain ⟨_,_,_,lo,hi,single,_⟩ := of_decide_eq_true (show decide _ = true from checked)
    have ready := (archive.endpoint.refined.machine.gateAt sel lo hi).ready single ({} : StepInputs)
    exact restorable_complete (ready.attemptState i.bits) value
  · cases ph

/-- Switching PID 1 to an ordinary wrapper return takes the thread controls
from its saved context and the system controls from the switch source. -/
theorem switchIn_return_ready {h s w u es} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (off : s.external.current ≠ some pid1) (step : Engine.step P s (.schedule pid1) = .next u es)
    (ret : u.RIP.toNat ∈ ordinaryRets) (cpu : VM.ProcessorReady u) : ReadyToStepAt 0 true u := by
  obtain ⟨t,ctx,found,parked,restored,_⟩ := switchIn_restoresUser src.machine off step
  have capture : Machine.ThreadContext.capture u = ctx := congrArg Machine.ThreadContext.capture restored
  obtain ⟨pre,first,tail,v,split,archive,origin,_,peers,_⟩ :=
    parkedInterval_of_source inv src ctx ⟨t,found,parked⟩
  have res : RestorableContext ctx := by
    rcases origin with ⟨selected,saved⟩ | ⟨task,entry,value,was,carries,_,complete⟩
    · have pc : first.before.RIP = u.RIP := congrArg Machine.ThreadContext.RIP (capture.trans saved).symm
      have range : ∀ n ∈ ordinaryRets, 0x400000 ≤ n ∧ n < 0x407000 ∧ n ∉ ReleasePC.repeatString := by decide +kernel
      obtain ⟨lo,hi,single⟩ := range _ (pc ▸ ret)
      rw [saved]
      exact restorable_capture ((archive.endpoint.refined.machine.gateAt selected lo hi).ready single {})
    · rw [complete]
      exact restorable_entry archive (src.earlier split) was carries value
  have same : {ctx.installUser u with external := u.external} = u := by rw [restored]; rfl
  exact same ▸ res u u.external cpu

/-- A captured gate instruction retains its thread controls even if it was
parked mid-REP. The scheduler installs the saved repeat flag with the context. -/
theorem switchIn_captured_mid {h s u es old} (mi : MachineInv s)
    (off : s.external.current ≠ some pid1) (step : Engine.step P s (.schedule pid1) = .next u es)
    (saved : CapturedGateAt h s u old) (cpu : VM.ProcessorReady u) (i : StepInputs) :
    LinuxUserProofs.ReadyMidRepAt i.tsc i.pageFaultPresent u := by
  obtain ⟨_,ctx,_,_,restored,_⟩ := switchIn_restoresUser mi off step
  obtain ⟨_,_,_,_,_,gate,capture,_⟩ := saved
  let cleared : KernelState := {old with Repeat_String_Operation := false}
  have source : ReadyToStepAt 0 true cleared := gate.mid {}
  have ready := restorable_capture source u u.external cpu
  have same : {(Machine.ThreadContext.capture cleared).installUser u with external := u.external} =
      {u with Repeat_String_Operation := false} := by
    change {({Machine.ThreadContext.capture old with Repeat_String_Operation := false}).installUser u
      with external := u.external} = _
    rw [← capture, restored]
    rfl
  rw [same] at ready
  exact ready.of_inputs

/-- The instruction guards and executable bytes of a captured location after
the parent is switched back in. -/
def SwitchInGuards (u : KernelState) : Prop :=
  (∀ loc, Control.locate u.RIP = some loc → ∀ t, Control.GuardFrame t u →
    ∀ i : StepInputs, Control.guards t.RIP (attemptState t i.bits) loc.body) ∧
    (u.Repeat_String_Operation = true → RepStringAt u.external u.RIP)

theorem switchIn_captured_gate {h s u es old} (mi : MachineInv s)
    (off : s.external.current ≠ some pid1) (step : Engine.step P s (.schedule pid1) = .next u es)
    (saved : CapturedGateAt h s u old) (cpu : VM.ProcessorReady u) (guards : SwitchInGuards u) :
    Control.GateInstruction u := by
  have mid := switchIn_captured_mid mi off step saved cpu
  obtain ⟨_,_,_,_,_,gate,capture,_⟩ := saved
  have rip : u.RIP = old.RIP := congrArg Machine.ThreadContext.RIP capture
  obtain ⟨loc,atOld,_⟩ := gate.guardedLocation
  have atNew : Control.locate u.RIP = some loc := rip ▸ atOld
  refine ⟨⟨loc,atNew,guards.1 loc atNew⟩,mid,?_⟩
  intro repeating
  have flag : u.Repeat_String_Operation = old.Repeat_String_Operation :=
    congrArg Machine.ThreadContext.Repeat_String_Operation capture
  exact ⟨rip ▸ (gate.repeated (flag ▸ repeating)).1,guards.2 repeating⟩

end ProvableZdr.Gate.Proof.QuietRest
