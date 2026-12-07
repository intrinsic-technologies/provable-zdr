import ProvableZdr.Gate.CryptoBridge.Walk.StackArguments

namespace ProvableZdr.Gate.CryptoBridge
open Proof Proof.Crypto Spec Spec.Gate Prelude X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open P256.Proofs.Program
attribute [local instance] bodyBindings

/-- Stack membership composes across an arbitrary pair of nested frames. -/
theorem nestedSubframe {s child : RamState} {outer depth reserve a : Nat} (stack : Stack.Valid s outer)
    (sp : stackPtr child = stackPtr s - BitVec.ofNat 64 depth) (fits : depth + reserve ≤ outer)
    (hit : (Stack.region child reserve).Contains a) : (Stack.region s outer).Contains a := by
  have bounds := stack_bounds stack
  have addr := stack_sub_toNat stack (show depth ≤ outer by omega)
  rcases hit with ⟨lo,hi⟩
  change (stackPtr child).toNat-reserve ≤ a at lo
  rw [stack_region_end,sp,addr] at hi
  rw [sp,addr] at lo
  constructor
  · change (stackPtr s).toNat-outer ≤ a
    omega
  · rw [stack_region_end]
    omega

theorem nestedRegisterRegion {s child : RamState} {outer offset len a : Nat} {reg : Syntax.Reg}
    (stack : Stack.Valid s outer) (addr : child.regValue reg = stackPtr s - BitVec.ofNat 64 offset)
    (fits : offset ≤ outer) (extent : len ≤ offset+8) (hit : (registerRegion child reg len).Contains a) :
    (Stack.region s outer).Contains a := by
  apply stack_buffer_contains stack fits extent
  change (MemoryRegion.mk (child.regValue reg).toNat len).Contains a at hit
  rwa [addr] at hit

/-- A bounded register region contained in the measured writable footprint can
be read by any later nested callee through the same entry view. -/
theorem ownedRegisterCovers {h e ret state initial f g n m} {child : RamState} {reg : Syntax.Reg} {bytes}
    (w : Wrapper) (v : EntryView e.after initial) (rc : Reached installed h e.before)
    (ep : Endpoint installed h e.before state) (call : CryptoCall (operation w).2.image e ret)
    (fp : Footprint v (operation w).2.image)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (bounded : (registerRegion child reg bytes).Bounded)
    (inside : ∀ a, (registerRegion child reg bytes).Contains a →
      w.writeFootprint ((operation w).2.image.output e.after) (stackPtr e.after).toNat (stackPtr e.after).toNat a) :
    v.Covers (registerRegion child reg bytes) := by
  intro j
  have short : j.val < bytes := j.isLt
  change (child.regValue reg).toNat + bytes < 2^32 at bounded
  change v.watch (BitVec.ofNat 64 ((child.regValue reg).toNat+j.val))
  have loc : (BitVec.ofNat 64 ((child.regValue reg).toNat+j.val)).toNat = (child.regValue reg).toNat + j.val :=
    Nat.mod_eq_of_lt (by omega)
  apply ScalarStore.watchFootprint fp src (keyResidentAtEntry w v rc ep call fp)
  · rw [loc]
    omega
  · rw [loc]
    apply inside
    change (child.regValue reg).toNat ≤ _ ∧ _ < (child.regValue reg).toNat+bytes
    omega

end ProvableZdr.Gate.CryptoBridge
