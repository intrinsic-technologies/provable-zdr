import ProvableZdr.Gate.Proof.Sub.Port.AttestLoadCursor
import ProvableZdr.Gate.Proof.Sub.Port.AttestCuts
import ProvableZdr.Gate.Proof.AttestSiteEmission
import ProvableZdr.Gate.Proof.AttestDrawCompletion
import ProvableZdr.Gate.Proof.CallActor
import ProvableZdr.Gate.Contracts.Receive.AttestDrawCall
import ProvableZdr.Gate.Contracts.Reply.SavedEntryIssue
import ProvableZdr.Gate.Census.Prov.DrawSteps

/-! # `AttestReturnCuts` from the encoder walk and the carried PID-1 table

Assembles `attest_cuts_of_operands` (AttestBufferCuts.lean):
- `encoder`: `AttestWalk.attest_load_143`;
- `buffer`: the getrandom destination from the carried PID-1 table
  (`inv.extra.pid1Frames`, Pid1Table's selected clause), adapted from
  `attest_draw_buffer_of_table` (AttestMonitorLeaves.lean);
- `issued`: `savedEntryIssue_of_machine reached_machineInv`.
The remaining hypothesis is `AttestWalk.SessionAtEncoder` (RBX at 0x402d7e),
`Sub.Kept.Session.rbx_session`. `census` and `phase` are ZdrInstance's leaves. -/

namespace ProvableZdr.Gate.Proof.Sub.Port
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls Contracts.Wire CallSetup X86 X86Proofs X86.UserProcess
open ProvableZdr.Gate.Proof

set_option maxRecDepth 8192 in
/-- The draw writes the 32-byte seed buffer: the saved arguments are those of the getrandom CALL
at 0x401453, whose RDI is the table's seed pointer (carried Pid1Table, selected clause). -/
theorem attest_draw_buffer {h s w d u es c} (edge : AttestReturnEdge MachineInv h s w d u es c)
    (nr : c.nr = 318) :
    0x408000 ≤ c.args.arg1.toNat ∧ c.args.arg1.toNat + (Getrandom.Arguments.decode c.args).count ≤ 0x554728 := by
  have issued : SavedEntryIssue := savedEntryIssue_of_machine reached_machineInv
  have pid := attest_actor edge.site c.tid (call_actor edge.call)
  obtain ⟨⟨answers, rfl⟩, _⟩ :=
    Receive.attest_draw_reply_active issued edge.inv edge.machine edge.step edge.call pid nr
  obtain ⟨p, pending, num, args, _⟩ := Contracts.Attempt.call_reply rfl edge.call
  revert p pending num args
  rw [pid]
  intro p pending num args
  have n318 : Engine.syscallNumber p.entry.context = 318 := BitVec.toNat_inj.mp (num.symm.trans nr)
  obtain ⟨pre, issue, tail, cut, mark, arg1, arg2, _⟩ :=
    Receive.attest_pending_draw_call Coverage.gateTransferCoverage_local reached_machineInv issued
      edge.inv p pending n318
  obtain ⟨v, src⟩ := edge.inv.prefix pre.length issue (by simp [cut])
  have snap : Invariant installed pre issue.before v := by simpa [cut] using src
  obtain ⟨i, choice, active, pc⟩ := parentInstruction_source mark
  have listed : (Census.Prov.gateTable (Machine.ThreadContext.capture issue.before).RIP.toNat).isSome := by
    change (Census.Prov.gateTable issue.before.RIP.toNat).isSome = true
    rw [pc]
    rfl
  have rdi := Census.Prov.drawArgument_of_table (snap.extra.pid1Frames.2.2.2.2.1 active listed) pc
  rw [args]
  simp only [Getrandom.Arguments.decode] at *
  rw [arg1, rdi]
  simp [arg2, Getrandom.Arguments.count]

/-- **`AttestReturnCuts`** from the census and phase leaves and RBX at the encoder start. -/
theorem attest_cuts_of_session (census : AttestSiteSteps MachineInv) (phase : AttestReturnPhase MachineInv)
    (session : AttestWalk.SessionAtEncoder) : AttestReturnCuts MachineInv :=
  attest_cuts_of_premises Coverage.gateTransferCoverage_local reached_machineInv
    (savedEntryIssue_of_machine reached_machineInv) census phase
    (fun inv sel pc _ => AttestWalk.attest_load_143 session inv sel pc)
    (fun edge nr => attest_draw_buffer edge nr)

end ProvableZdr.Gate.Proof.Sub.Port
