import ProvableZdr.Gate.CryptoBridge.Walk.NestedStack
import P256.Proofs.Program.StackBuffer

namespace ProvableZdr.Gate.CryptoBridge
open Proof Proof.Crypto Spec Spec.Gate Prelude X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open P256.Proofs.Program
attribute [local instance] bodyBindings

/-- A nested call's argument register names a bounded interval of the outer wrapper's stack. -/
theorem stackArgumentInside {e ret initial im off bytes reg} {callee : RamState} (w : Wrapper) (v : EntryView e.after initial)
    (call : CryptoCall im e ret) (stack : Stack.Valid initial w.stackBudget)
    (addr : callee.regValue reg = stackPtr initial - BitVec.ofNat 64 off)
    (below : off ≤ w.stackBudget) (above : bytes ≤ off) {a}
    (hit : (registerRegion callee reg bytes).Contains a) :
    w.writeFootprint (im.output e.after) (stackPtr e.after).toNat (stackPtr e.after).toNat a := by
  have contains : (MemoryRegion.mk (stackPtr initial - BitVec.ofNat 64 off).toNat bytes).Contains a := by
    change (MemoryRegion.mk (callee.regValue reg).toNat bytes).Contains a at hit
    rwa [addr] at hit
  have pos := stack_sub_toNat stack below
  have room := stack_bounds stack
  have entry : stackPtr initial = stackPtr e.after := v.registers .rsp
  change _ ≤ a ∧ a < _ at contains
  change (stackPtr initial - BitVec.ofNat 64 off).toNat ≤ a ∧
    a < (stackPtr initial - BitVec.ofNat 64 off).toNat + bytes at contains
  rw [pos] at contains
  apply Or.inr ∘ Or.inl
  change (stackPtr e.after).toNat - w.stackBudget ≤ a ∧ a < (stackPtr e.after).toNat
  rw [← entry]
  omega

/-- Every byte of a bounded stack argument is part of the selected RAM view. -/
theorem stackArgumentCovers {h e ret state initial f g n m im off bytes reg} {callee : RamState}
    (w : Wrapper) (v : EntryView e.after initial) (rc : Reached installed h e.before)
    (ep : Endpoint installed h e.before state) (call : CryptoCall im e ret)
    (stack : Stack.Valid initial w.stackBudget) (fp : Footprint v im)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (addr : callee.regValue reg = stackPtr initial - BitVec.ofNat 64 off)
    (below : off ≤ w.stackBudget) (above : bytes ≤ off+8) : v.Covers (registerRegion callee reg bytes) := by
  intro j
  have short : j.val < bytes := j.isLt
  have low := (stack_sub_readable stack (offset := off) (len := bytes) below above).low
  change v.watch (BitVec.ofNat 64 ((callee.regValue reg).toNat + j.val))
  rw [addr,BitVec.ofNat_add,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  apply ScalarStore.watchFootprint fp src (keyResidentAtCall w v rc ep call fp)
  · have val : (BitVec.ofNat 64 j.val).toNat = j.val := Nat.mod_eq_of_lt (by omega)
    rw [BitVec.toNat_add_of_lt (by rw [val]; omega),val]
    omega
  · exact stackBytesInside w v call stack below above ⟨j.val,short,rfl⟩

end ProvableZdr.Gate.CryptoBridge
