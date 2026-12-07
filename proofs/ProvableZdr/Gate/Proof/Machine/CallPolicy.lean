import ProvableZdr.Gate.Proof.Machine.Defs
import ProvableZdr.Gate.Contracts.Attempt.Wait
import ProvableZdr.Gate.Contracts.Cleanup.Calls
import ProvableZdr.Gate.Proof.ReplyCatalogCases

namespace ProvableZdr.Gate.Proof.CallPolicy
open Spec Spec.Gate LinuxUser

/-- Classify the saved entry that supplied the observed call, including retries. -/
inductive Source (s : KernelState) (c : Call) : Prop where
  | parent {pc} (tid : c.tid = pid1) (regs : Coverage.Pid1CallRegisters pc c.nr c.args)
  | child (tid : c.tid ≠ pid1) (gate : childExecutable s c.tid ≠ some 4)
      (number : c.nr ∈ childGateNumbers)
  | engine (tid : c.tid ≠ pid1) (image : childExecutable s c.tid = some 4)
      (number : c.nr ∈ Llama2c.allowedNumbers) (args : Llama2c.argsOk c.nr c.args = true)

theorem source {h s w d u es c} (inv : Invariant installed h s w) (mi : MachineInv s)
    (sites : Coverage.Pid1CallSites s) (call : (Edge.mk s d u es).call = some c) : Source s c := by
  by_cases parent : c.tid = pid1
  · obtain ⟨_, _, regs⟩ := (sites inv.reached call parent).measured
    exact .parent parent regs
  cases d <;> try contradiction
  case reply answers =>
    obtain ⟨ref, _, nr, args, _⟩ := Contracts.Attempt.call_reply rfl call
    by_cases image : childExecutable s c.tid = some 4
    · have entry := (mi.childCalls.engine.pending c.tid parent ref image).1
      exact .engine parent image (nr ▸ entry.allowed) (by simpa only [nr, args] using entry.args)
    · exact .child parent image (nr ▸ (mi.childCalls.gate.pending _ parent ref image).allowed)
  case resume tid answers =>
    obtain ⟨rfl, task, entry, wait, found, phase, nr, args, _⟩ :=
      Contracts.Attempt.call_resume rfl call
    have waiting : ChildWaiting task.phase entry := .inl ⟨wait, phase⟩
    by_cases image : childExecutable s c.tid = some 4
    · have saved := mi.childCalls.engine.waiting _ _ _ parent found waiting image
      exact .engine parent image (nr ▸ saved.allowed) (by simpa only [nr, args] using saved.args)
    · exact .child parent image (nr ▸ (mi.childCalls.gate.waiting _ _ _ parent found waiting image).allowed)

/-- All three sources lie in the reply-handler census. -/
theorem Source.replyNumber {s c} (src : Source s c) : c.nr ∈ gateReplyNumbers := by
  cases src with
  | parent tid regs => exact (by decide : ([0,1,2,3,9,16,34,41,42,57,61,62,228,230,293,318] : List Nat) ⊆ gateReplyNumbers) regs.allowed
  | child tid gate number => exact (by decide : childGateNumbers ⊆ gateReplyNumbers) number
  | engine tid image number args => exact (by decide : Llama2c.allowedNumbers ⊆ gateReplyNumbers) number

end ProvableZdr.Gate.Proof.CallPolicy
