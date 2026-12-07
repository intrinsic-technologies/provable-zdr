import ProvableZdr.Gate.Proof.Sub.Kept.SlotCallsIssue

/-! # `InvariantExtra.pid1WriteBounds_at_issue` from the two operand facts

The issue-time write bounds of every PID-1 `SYSCALL` for the live stack set
`Extra.ProtByte (h ++ [e])`: the exhaustive issue proof
`Pid1Prov.pid1WriteBounds_of_operands` with its operand premises discharged.
* `policy`: the issue row of the PID-1 table carried in `Pid1Frames` (`SlotCalls.issueFacts`),
  through `syscall_registers_of_table`.
* `drawTable`: the same table at the draw CALL `0x401453` of the earlier state.
* `response`: the NSM response pointer in the request header is `0x44e040`
  (`Pid1Prov.responseOperand_of_rbx` with `IoctlRbx`).
* `spill`: `OutputSpill`.
The two operand facts `SlotCalls.Operands` (`IoctlRbx`, `OutputSpill`) are explicit premises.
`SlotCalls.ioctlRbx` proves the first, but through `Invariant.sourceFacts` (`Row.holds`), so it is
not used here: this file stays importable below `Machine/PendingFork.lean`, where the leaf is
consumed. The statement is the one of `InvariantExtra.pid1WriteBounds_at_issue`
(`Machine/Extra.lean`). -/

namespace ProvableZdr.Gate.Proof.Sub.Kept
open Spec Spec.Gate LinuxUser LinuxUser.Machine CallSetup Census Census.Prov Pid1Prov

private theorem drawCall_row : (gateTable 0x401453).isSome = true := by decide +kernel

/-- `InvariantExtra.pid1WriteBounds_at_issue`, from the two operand facts. -/
theorem pid1WriteBounds_at_issue_of (ops : SlotCalls.Operands) {h s w u es} {i : StepInputs}
    (inv : Invariant installed h s w) (src : SourceFacts h s) (on : Control.selected s)
    (site : s.RIP ∈ CallSetup.syscallPCs) (step : Engine.step P s (.run i) = .next u es) :
    ∃ task entry, u.external.task? pid1 = some task ∧ task.phase = .syscall entry ∧
      Extra.CallWriteBounds (Extra.ProtByte (h ++ [⟨s, .run i, u, es⟩])) u entry :=
  pid1WriteBounds_of_operands inv src on site
    (syscall_registers_of_table (SlotCalls.issueFacts src on site) site).1
    (fun _ source sel pc => source.extra.pid1Frames.2.2.2.2.1 sel
      (by change (gateTable _).isSome = true; rw [show (ThreadContext.capture _).RIP = _ from pc]
          exact drawCall_row))
    (fun pc _ space => responseOperand_of_rbx inv src.extra.transfers src.prefixMachine on pc
      (ops.rbx inv src on pc) space)
    ops.spill step

/-- The same, in the shape of a hypothesis over every reachable PID-1 `SYSCALL`. -/
def Pid1WriteBoundsAtIssue : Prop :=
  ∀ {h s w u es} {i : StepInputs}, Invariant installed h s w → SourceFacts h s →
    Control.selected s → s.RIP ∈ CallSetup.syscallPCs → Engine.step P s (.run i) = .next u es →
    ∃ task entry, u.external.task? pid1 = some task ∧ task.phase = .syscall entry ∧
      Extra.CallWriteBounds (Extra.ProtByte (h ++ [⟨s, .run i, u, es⟩])) u entry

theorem pid1WriteBoundsAtIssue_of (ops : SlotCalls.Operands) : Pid1WriteBoundsAtIssue :=
  fun inv src on site step => pid1WriteBounds_at_issue_of ops inv src on site step

end ProvableZdr.Gate.Proof.Sub.Kept
