import ProvableZdr.Gate.CryptoBridge.Walk.P256Nested
import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.Input
import ProvableZdr.Gate.CryptoBridge.Walk.ScalarStoreAccess

namespace ProvableZdr.Gate.CryptoBridge.P256Body
open Proof Proof.Crypto Prelude Spec Spec.Gate X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open P256.Spec.Program.Routines P256.Proofs.Program
attribute [local instance] bodyBindings

abbrev EcdhFrame (e : Edge) := Wrapper.ecdh.writeFootprint (CryptoImage.p256.output e.after)
    (stackPtr e.after).toNat (stackPtr e.after).toNat

private theorem stackInside {e ret initial a} (v : EntryView e.after initial) (call : CryptoCall .p256 e ret)
    (lo : (stackPtr initial).toNat-4104 ≤ a) (hi : a < (stackPtr initial).toNat) : EcdhFrame e a := by
  have ip : stackPtr initial = stackPtr e.after := v.registers .rsp
  have caller : (stackPtr e.after).toNat+8 = (stackPtr e.before).toNat := call.stack
  exact .inr (.inl ⟨ip ▸ lo,ip ▸ hi⟩)

theorem ecdh_nested_dest {e ret initial args} {s : RamState} {offset depth bytes reserve} (v : EntryView e.after initial)
    (call : CryptoCall .p256 e ret) (valid : ecdhOp.valid initial args)
    (dst : s.regValue .rdi = stackPtr initial - BitVec.ofNat 64 offset)
    (sp : stackPtr s = stackPtr initial - BitVec.ofNat 64 depth)
    (room : depth+reserve ≤ 4104) (bottom : offset ≤ 4104) (top : bytes ≤ offset) (pushed : 8 ≤ depth := by first | decide | omega) :
    ∀ a : Nat, (registerRegion s .rdi bytes).Contains a ∨ (Stack.region s reserve).Contains a → EcdhFrame e a := by
  have stack := stackOfValid .ecdh valid
  have limit := stack_bounds stack
  change 4104 ≤ (stackPtr initial).toNat ∧ _ at limit
  have ds := stack_sub_toNat stack (offset := offset) bottom
  have ss := stack_sub_toNat stack (offset := depth) (by change depth ≤ 4104; omega)
  intro a hit
  apply stackInside v call
  all_goals
    rcases hit with h | h
    · change (s.regValue .rdi).toNat ≤ a ∧ a < (s.regValue .rdi).toNat + bytes at h
      rw [dst,ds] at h
      omega
    · change (stackPtr s).toNat-reserve ≤ a ∧ a <
        (stackPtr s).toNat-reserve+((stackPtr s).toNat+8-((stackPtr s).toNat-reserve)) at h
      rw [sp,ss] at h
      omega

theorem ecdh_nested_reads {h e ret state initial args f g n m} {s : RamState} {reg bytes offset}
    (v : EntryView e.after initial) (rc : Reached installed h e.before)
    (ep : Endpoint installed h e.before state) (call : CryptoCall .p256 e ret)
    (valid : ecdhOp.valid initial args) (fp : Footprint v .p256)
    (cursor : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (address : s.regValue reg = stackPtr initial - BitVec.ofNat 64 offset)
    (fits : offset ≤ 4104) (top : bytes ≤ offset+8) : v.Covers (registerRegion s reg bytes) := by
  have stack := stackOfValid .ecdh valid
  have limit := stack_bounds stack
  change 4104 ≤ (stackPtr initial).toNat ∧ (stackPtr initial).toNat+8 < 2^32 at limit
  have ss := stack_sub_toNat stack (offset := offset) fits
  intro i
  have short : i.val < bytes := i.isLt
  change v.watch (BitVec.ofNat 64 ((s.regValue reg).toNat + i.val))
  rw [address,ss]
  apply ScalarStore.watchFootprint fp cursor (keyResidentAtCall .ecdh v rc ep call fp)
  · rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    have entry : stackPtr initial = stackPtr e.after := v.registers .rsp
    have caller : (stackPtr initial).toNat + 8 = (stackPtr e.before).toNat := by rw [entry]; exact call.stack
    apply Or.inr ∘ Or.inl
    change (stackPtr e.after).toNat - 4104 ≤ _ ∧ _ < (stackPtr e.before).toNat
    rw [← entry]
    constructor <;> omega

end ProvableZdr.Gate.CryptoBridge.P256Body
