import ProvableZdr.Gate.Contracts.CallSetup.BlockHistory

namespace ProvableZdr.Gate.Proof.CallSetup
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86Proofs

/-- The archived source of a step entering an interior path position
without executing its measured predecessor or preserving that position
while PID 1 was idle. -/
def ExceptionalIncoming (h : List Spec.Gate.Edge) (p : InstructionPath) : Prop :=
  ∃ pre e post cursor, h = pre ++ e :: post ∧ Invariant installed pre e.before cursor ∧
    ∃ j : Fin p.steps, parentAt e.after (p.pc (j.val+1)) ∧ ¬ p.arrival e j.val

/-- A measured path has no exceptional arrival in any actual PID-1 history
with its source invariants. Each consumer instantiates this with the path
whose interior it needs to protect. -/
def NoExceptionalIncoming (p : InstructionPath) : Prop :=
  ∀ {h s w}, Invariant installed h s w → ¬ ExceptionalIncoming h p

/-- Eliminate the exceptional edge in the generic history result at any
position along a protected path, including across a block boundary. -/
theorem noExceptional_history {p : InstructionPath} {h s w} (safe : ¬ ExceptionalIncoming h p)
    (inv : Invariant installed h s w) (away : ∀ j < p.steps, p.pc (j+1) ≠ 0x400000)
    {k : Nat} (bound : k ≤ p.steps) (pos : parentAt s (p.pc k)) :
    ∃ pre suffix, h = pre ++ suffix ∧ suffix.filterMap parentInstruction = (List.range k).map p.pc := by
  obtain yes | ⟨e,mem,j,inside,atPC,wrong⟩ := instruction_history inv.reached p away bound pos
  · exact yes
  · obtain ⟨pre,post,rfl⟩ := List.append_of_mem mem
    obtain ⟨cursor,source⟩ := inv.prefix pre.length e (by simp)
    exact (safe ⟨pre,e,post,cursor,rfl,by simpa using source,⟨j,inside⟩,atPC,wrong⟩).elim

theorem NoExceptionalIncoming.history {p : InstructionPath} (safe : NoExceptionalIncoming p)
    {h s w} (inv : Invariant installed h s w) (away : ∀ j < p.steps, p.pc (j+1) ≠ 0x400000)
    {k : Nat} (bound : k ≤ p.steps) (pos : parentAt s (p.pc k)) :
    ∃ pre suffix, h = pre ++ suffix ∧ suffix.filterMap parentInstruction = (List.range k).map p.pc :=
  noExceptional_history (safe inv) inv away bound pos

end ProvableZdr.Gate.Proof.CallSetup
