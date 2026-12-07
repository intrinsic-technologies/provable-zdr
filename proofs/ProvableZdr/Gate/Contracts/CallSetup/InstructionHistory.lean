import ProvableZdr.Gate.Proof.Invariant

namespace ProvableZdr.Gate.Proof.CallSetup
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86Proofs

/-- The PC of a PID-1 user instruction in the history. A run decision while
another task is current does not contribute an instruction to this trace. -/
def parentInstruction (e : Spec.Gate.Edge) : Option (BitVec 64) :=
  match e.decision with
  | .run _ => if e.before.external.current == some pid1 &&
      (e.before.external.task? pid1).any (fun t => t.phase.isUser) then some e.before.RIP else none
  | _ => none

/-- Consecutive instructions on a measured execution path. The last
position can be the entry of the successor block of a conditional branch. -/
structure InstructionPath where
  pc : Nat → BitVec 64
  steps : Nat

def parentAt (s : KernelState) (pc : BitVec 64) : Prop :=
  ∃ ctx, Control.scrubContext s = some ctx ∧ ctx.RIP = pc

/-- The two permitted ways to arrive at interior position j+1 in a
straight-line span. A scheduler edge can restore a parked PID-1 context. -/
def InstructionPath.arrival (b : InstructionPath) (e : Spec.Gate.Edge) (j : Nat) : Prop :=
  (parentInstruction e = none ∧ parentAt e.before (b.pc (j+1))) ∨
  (parentInstruction e = some (b.pc j) ∧ parentAt e.before (b.pc j))

private def recorded (b : InstructionPath) (h : List Spec.Gate.Edge) (k : Nat) : Prop :=
  ∃ pre suffix, h = pre ++ suffix ∧ suffix.filterMap parentInstruction = (List.range k).map b.pc

private theorem recorded_snoc {b h k} {e : Spec.Gate.Edge} (past : recorded b h k) :
    (parentInstruction e = none → recorded b (h ++ [e]) k) ∧
    (parentInstruction e = some (b.pc k) → recorded b (h ++ [e]) (k+1)) := by
  obtain ⟨pre, suffix, rfl, tail⟩ := past
  constructor <;> intro step <;> refine ⟨pre, suffix ++ [e], List.append_assoc .., ?_⟩
  · simp [List.filterMap_append, step, tail]
  · simp [List.filterMap_append, step, tail, List.range_succ]

/-- Reconstruct a block suffix from the actual joint history. If it is
absent, the same history contains a concrete edge into a specific interior
position. The edge failed both tests for arrival. One requires a decision
with no PID-1 user run that preserved the PC. The other requires a PID-1 run
from the preceding instruction. -/
theorem instruction_history {h s} (reach : Reached installed h s) (b : InstructionPath)
    (away : ∀ j < b.steps, b.pc (j+1) ≠ 0x400000) {k : Nat} (bound : k ≤ b.steps)
    (pos : parentAt s (b.pc k)) :
    (∃ pre suffix, h = pre ++ suffix ∧ suffix.filterMap parentInstruction = (List.range k).map b.pc) ∨
    ∃ e ∈ h, ∃ j < b.steps, parentAt e.after (b.pc (j+1)) ∧ ¬ b.arrival e j := by
  classical
  change recorded b h k ∨ _
  induction reach generalizing k with
  | boot ok loaded =>
    cases k with
    | zero => exact .inl ⟨[], [], rfl, rfl⟩
    | succ j =>
      obtain ⟨ctx, atCtx, atPC⟩ := pos
      have entry := (boot_machine (img := Img.image) rfl loaded).entry
      have initial := Control.bootContext entry (boot_pid1_process loaded).2 ctx atCtx
      exact (away j (by omega) (atPC.symm.trans initial)).elim
  | @snoc h s d t es _ _ ih =>
    let e : Spec.Gate.Edge := ⟨s, d, t, es⟩
    have inherit {j} (old : ∃ a ∈ h, ∃ n < b.steps, parentAt a.after (b.pc (n+1)) ∧ ¬ b.arrival a n) :
        recorded b (h ++ [e]) j ∨ ∃ a ∈ h ++ [e], ∃ n < b.steps,
          parentAt a.after (b.pc (n+1)) ∧ ¬ b.arrival a n := by
      obtain ⟨a, mem, rest⟩ := old
      exact .inr ⟨a, List.mem_append_left _ mem, rest⟩
    cases k with
    | zero => exact .inl ⟨h ++ [e], [], by simp [e], rfl⟩
    | succ j =>
      by_cases localEdge : b.arrival e j
      · obtain ⟨quiet, previous⟩ | ⟨executed, previous⟩ := localEdge
        · obtain past | earlier := ih bound previous
          · exact .inl ((recorded_snoc past).1 quiet)
          · exact inherit earlier
        · obtain past | earlier := ih (by omega : j ≤ b.steps) previous
          · exact .inl ((recorded_snoc past).2 executed)
          · exact inherit earlier
      · exact .inr ⟨e, by simp [e], j, by omega, pos, localEdge⟩

end ProvableZdr.Gate.Proof.CallSetup
