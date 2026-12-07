import ProvableZdr.Gate.CryptoBridge.Walk.GuardedTrace

namespace ProvableZdr.Gate.CryptoBridge
open X86 X86.Machine X86.UserProcess X86Proofs

/-- Register each literal row against its measured guard and write components.
The raw proof supplies the read or write precondition for memory operands. -/
macro "check_block_rows " rows:Lean.Parser.Tactic.simpLemma : tactic => `(tactic| (
  intro row member
  simp only [$rows, List.mem_cons, List.not_mem_nil, or_false] at member
  repeat' (apply Or.elim member <;> clear member <;> intro member)
  all_goals
    subst row
    intro s ip ready pre
    apply BodyTable.checkRawRow _ rfl ?guard ?components ip ready pre
    case components => intro t; rfl
    case guard =>
      intro t pos raw
      first | exact pos | exact raw | exact ⟨pos, raw.read.low, raw.read.mem⟩
            | exact ⟨pos, ⟨raw.write.low, raw.write.mem, raw.write.tables⟩, raw.write.mem⟩
            | exact ⟨pos, raw.write.low, raw.write.mem, raw.write.tables⟩))

theorem memWordWithin {base addr : BitVec 64} {off width size : Nat}
    (fits : off + width ≤ size)
    (word : (Component.mem (base + BitVec.ofNat 64 off) width).Covers addr) :
    (Component.mem base size).Covers addr := by
  obtain ⟨j, hj, rfl⟩ := word
  exact ⟨off+j, by omega, by simp only [BitVec.ofNat_add, BitVec.add_assoc]⟩

end ProvableZdr.Gate.CryptoBridge
