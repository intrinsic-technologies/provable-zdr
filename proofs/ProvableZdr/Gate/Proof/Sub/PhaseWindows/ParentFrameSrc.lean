import ProvableZdr.Gate.Proof.Sub.PhaseWindows.ParentIsolationAt
import ProvableZdr.Gate.Proof.Machine.ParentFrame

/-! # The visible parent's frame across a child step, from the source facts

`childStepParentFrame` (`ParentFrames.lean`) reads `PrefixAt` and `ParentIsolationAt` at every
invariant state through `Invariant.sourceFacts`. Its handler census (`childHandlersReadAt_of_prefix`)
reads the prefix facts only at the state it is given, so the census holds pointwise
(`handlersRead_on`) and the frame follows from the source facts of the one state
(`childStepParentFrame_src`), below `Machine/HistoryInduction`. -/

namespace ProvableZdr.Gate.Proof.Sub.PhaseWindows
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs CallSetup

/-- The raw child handlers keep a readable byte of PID 1, from the prefix facts and the isolation
of the one state: `childRawHandlersRead_of`, `childMmapExecExitRead_of`, `childExecExitRead_of`
and `ChildExecRead.execve_readOn` at that state. -/
theorem rawHandlersRead_on {h s w} (inv : Invariant installed h s w) (mi : MachineInv s)
    (pk : PrefixData s.external) (iso : KernelFrame.ParentIsolation s.external)
    (answers : List Syscalls.Answer) (a : Nat) (b : UInt8) (read : Control.gateByte s a = some b) :
    KernelFrame.HandlerReadOn [0,1,9,19,20,59,231] s answers a b := by
  intro tid r call child found member ran
  by_cases io : (Engine.syscallNumber call.entry.context).toNat ∈ [0,1,19,20]
  · exact ChildReadsIO.io_readOn inv mi pk read (iso.readonly a) call child found io ran
  by_cases nine : (Engine.syscallNumber call.entry.context).toNat ∈ [9]
  · exact ChildMmapRead.mmap_readOn inv mi pk read call child found nine ran
  by_cases exit : (Engine.syscallNumber call.entry.context).toNat ∈ [231]
  · exact ChildExitRead.exitGroup_readOn inv mi pk read (iso.readonly a) call child found exit ran
  have exec : (Engine.syscallNumber call.entry.context).toNat ∈ [59] :=
    (show ∀ n ∈ [0,1,9,19,20,59,231], n ∉ [0,1,19,20] → n ∉ [9] → n ∉ [231] → n ∈ [59] by decide)
      _ member io nine exit
  exact ChildExecRead.execve_readOn inv mi pk read (iso.readonly a) call child found exec ran

/-- `ChildHandlersReadAt` at one state, from its prefix facts and isolation. -/
theorem handlersRead_on {h s w} (inv : Invariant installed h s w) (mi : MachineInv s)
    (pk : PrefixData s.external) (iso : KernelFrame.ParentIsolation s.external)
    (answers : List Syscalls.Answer) (a : Nat) (b : UInt8) (read : Control.gateByte s a = some b) :
    KernelFrame.HandlerReadOn [0,1,2,9,19,20,59,231,302] s answers a b :=
  KernelFrame.HandlerReadOn.of_io_mmap_exec_exit inv mi pk read (iso.readonly a)
    (rawHandlersRead_on inv mi pk iso answers a b read)

/-- A visible parent keeps its context and saved CALL slots across a child step, from the prefix
facts and isolation of the step's source. -/
theorem childStepParentFrame_on {h w} {e : Edge} {ctx : Machine.ThreadContext} (f : CallFrame)
    (inv : Invariant installed h e.before w) (mi : MachineInv e.before)
    (pk : PrefixData e.before.external) (noKvm : NoKvmDevice e.before.external)
    (iso : KernelFrame.ParentIsolation e.before.external)
    (step : Engine.step P e.before e.decision = .next e.after e.events)
    (shown : Control.scrubContext e.before = some ctx) (idle : parentInstruction e = none) :
    Control.scrubContext e.after = Control.scrubContext e.before ∧ (SlotSaved e.before f → SlotSaved e.after f) :=
  childStepParentFrame_of_isolation f inv mi pk noKvm iso step shown idle
    (fun ans _ _ _ _ b read => handlersRead_on inv mi pk iso ans _ b read)

/-- `ChildStepParentFrame'` at a source with source facts. -/
theorem childStepParentFrame_src {h w} {e : Edge} {ctx : Machine.ThreadContext} (f : CallFrame)
    (inv : Invariant installed h e.before w) (src : SourceFacts h e.before)
    (step : Engine.step P e.before e.decision = .next e.after e.events)
    (_child : outstandingChild h ≠ none) (shown : Control.scrubContext e.before = some ctx)
    (idle : parentInstruction e = none) :
    Control.scrubContext e.after = Control.scrubContext e.before ∧ (SlotSaved e.before f → SlotSaved e.after f) :=
  childStepParentFrame_on f inv src.machine (src.extra.prefixData src.machine) src.extra.noKvmDevice
    src.extra.parentIsolation step shown idle

end ProvableZdr.Gate.Proof.Sub.PhaseWindows
