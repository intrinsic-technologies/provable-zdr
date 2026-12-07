import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.ScanPatterns

/-! # From measured instruction effects to the descriptor scan's register updates -/

namespace ProvableZdr.Gate.Proof.Sub.Pid1FdSources.Scan
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs X86 X86Proofs

/-- A register write invalidates both its full value and its low byte.
Measured assignments recover the fields the scan needs from that write. -/
def effect (writes : List Syntax.Reg) (assign : List (Field × Expr)) : Update :=
  ⟨assign,writes.flatMap fun r => [.reg r,.byte r]⟩

def measured (assign : List (Field × Expr)) (before after : ThreadContext) : Prop :=
  ∀ f e, (f,e) ∈ assign → f.get after = e.eval (Field.get before)

private theorem member_of_lookup {f : Field} {e : Expr} {rows : List (Field × Expr)}
    (hit : rows.lookup f = some e) : (f,e) ∈ rows := by
  induction rows with
  | nil => simp at hit
  | cons b tail ih =>
    obtain ⟨key,v⟩ := b
    rw [List.lookup_cons] at hit
    split at hit
    · rename_i eq
      obtain rfl : f = key := by simpa using eq
      cases hit
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih hit)

theorem effect_preserves {assign writes fields before after}
    (regs : ∀ r ∉ writes, after.get r = before.get r) (sets : measured assign before after) :
    (effect writes assign).Preserves fields before after := by
  intro f _ e rhs
  change (match assign.lookup f with
    | some x => some x
    | none => if f == .zero || (writes.flatMap fun r => [Field.reg r,.byte r]).contains f then none else some (.field f)) = some e at rhs
  cases hit : assign.lookup f with
  | some expr =>
    rw [hit] at rhs
    obtain rfl := Option.some.inj rhs
    exact sets _ _ (member_of_lookup hit)
  | none =>
    rw [hit] at rhs
    change (if f == .zero || (writes.flatMap fun r => [Field.reg r,.byte r]).contains f then none else some (.field f : Expr)) = some e at rhs
    split at rhs
    · cases rhs
    · rename_i kept
      cases rhs
      cases f with
      | zero => simp at kept
      | reg r =>
        apply regs
        intro wr
        apply kept
        rw [Bool.or_eq_true]
        exact Or.inr (List.contains_iff_mem.mpr (List.mem_flatMap.mpr ⟨r,wr,by simp⟩))
      | byte r =>
        apply congrArg (fun v : BitVec 64 => (v.setWidth 8).setWidth 64)
        apply regs
        intro wr
        apply kept
        rw [Bool.or_eq_true]
        exact Or.inr (List.contains_iff_mem.mpr (List.mem_flatMap.mpr ⟨r,wr,by simp⟩))

end ProvableZdr.Gate.Proof.Sub.Pid1FdSources.Scan
