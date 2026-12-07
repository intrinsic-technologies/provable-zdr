import ProvableZdr.Gate.Proof.Crypto.BridgeEntry
import P256.Proofs.Program.Stack

namespace ProvableZdr.Gate.CryptoBridge
open Proof Spec Spec.Gate Prelude X86 X86.Machine X86Proofs LinuxUser

/-- A measured CALL places the caller's RSP eight bytes above the entry RSP.
Convert a raw stack-component bound to the owned footprint of the very same call. -/
theorem stackBytesInside {e ret initial a offset bytes} (w : Wrapper) (v : Crypto.EntryView e.after initial)
    {im} (call : CryptoCall im e ret) (stack : Stack.Valid initial w.stackBudget)
    (fitsBelow : offset ≤ w.stackBudget) (fitsAbove : bytes ≤ offset + 8)
    (hit : (Component.mem (stackPtr initial - BitVec.ofNat 64 offset) bytes).Covers a) :
    w.writeFootprint (im.output e.after) (stackPtr e.after).toNat (stackPtr e.before).toNat a.toNat := by
  obtain ⟨j, short, rfl⟩ := hit
  have entry : stackPtr initial = stackPtr e.after := v.registers .rsp
  have natBase := P256.Proofs.Program.stack_sub_toNat stack fitsBelow
  have limit := P256.Proofs.Program.stack_bounds stack
  have caller : (stackPtr e.after).toNat + 8 = (stackPtr e.before).toNat := call.stack
  have small : (BitVec.ofNat 64 j).toNat = j := Nat.mod_eq_of_lt (by omega)
  have byte : (stackPtr initial - BitVec.ofNat 64 offset + BitVec.ofNat 64 j).toNat =
      (stackPtr initial).toNat - offset + j := by
    rw [BitVec.toNat_add_of_lt (by rw [small]; omega), small, natBase]
  refine Or.inr (Or.inl ?_)
  rw [← entry] at caller ⊢
  simp only [byte]
  omega

/-- A stack store ending below the entry RSP lies in the tighter invocation frame. -/
theorem stackBytesInsideEntry {e : Edge} {initial a offset bytes} (w : Wrapper) (v : Crypto.EntryView e.after initial)
    {im : CryptoImage} (stack : Stack.Valid initial w.stackBudget)
    (fitsBelow : offset ≤ w.stackBudget) (fitsAbove : bytes ≤ offset)
    (hit : (Component.mem (stackPtr initial - BitVec.ofNat 64 offset) bytes).Covers a) :
    w.writeFootprint (im.output e.after) (stackPtr e.after).toNat (stackPtr e.after).toNat a.toNat := by
  obtain ⟨j, short, rfl⟩ := hit
  have entry : stackPtr initial = stackPtr e.after := v.registers .rsp
  have natBase := P256.Proofs.Program.stack_sub_toNat stack fitsBelow
  have limit := P256.Proofs.Program.stack_bounds stack
  have small : (BitVec.ofNat 64 j).toNat = j := Nat.mod_eq_of_lt (by omega)
  have byte : (stackPtr initial - BitVec.ofNat 64 offset + BitVec.ofNat 64 j).toNat =
      (stackPtr initial).toNat - offset + j := by
    rw [BitVec.toNat_add_of_lt (by rw [small]; omega), small, natBase]
  refine Or.inr (Or.inl ?_)
  rw [← entry]
  simp only [byte]
  omega

end ProvableZdr.Gate.CryptoBridge
