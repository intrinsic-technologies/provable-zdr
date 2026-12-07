import ProvableZdr.Gate.CryptoBridge.Walk.FieldMemory
import ProvableZdr.Gate.CryptoBridge.Walk.NestedRanges
import P256.Proofs.Program.ScalarFrame.Output

namespace ProvableZdr.Gate.CryptoBridge.P256Body.FieldWalk
open Proof Proof.Crypto Spec Spec.Gate Prelude X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open P256.Proofs.Program P256.Proofs.Field P256.Proofs.Field.Schoolbook
attribute [local instance] bodyBindings

def calleeAddress (s : RamState) (right : Syntax.Reg) (reserve : Nat) : Area → BitVec 64
  | .left => s.regValue .rsi
  | .right => s.regValue right
  | .scratch => stackPtr s - BitVec.ofNat 64 reserve
  | .output => s.regValue .rdi

theorem calleeMemory {w : Wrapper} {h e ret state initial f g n m s pc reserve sb ob} {t : RamState} {reg : Syntax.Reg}
    (v : EntryView e.after initial) (rc : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall (operation w).2.image e ret) (fp : Footprint v (operation w).2.image)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (pre : CalleePre s (returnBoundary initial) pc 32 ob reserve)
    (rsp : stackPtr t = stackPtr s - BitVec.ofNat 64 reserve)
    (rhsBound : (registerRegion s reg 32).Bounded) (rhsAlloc : (registerRegion s reg 32).Allocated s.external)
    (fits : sb ≤ reserve+8) (scratchPositive : 0 < sb) (outPositive : 0 < ob)
    (left : v.Covers (registerRegion s .rsi 32)) (right : v.Covers (registerRegion s reg 32))
    (stack : ∀ a, (Stack.region s reserve).Contains a → p256Owned w e a)
    (output : ∀ a, (registerRegion s .rdi ob).Contains a → p256Owned w e a) :
    Memory (w := w) v s sb ob (calleeAddress s reg reserve) := by
  have bounded := stack_buffer_bounded pre.stack (offset := reserve) (len := sb) (Nat.le_refl _) fits
  have inStack := fun a (hit : (MemoryRegion.mk (stackPtr s - BitVec.ofNat 64 reserve).toNat sb).Contains a) =>
    stack_buffer_contains pre.stack (offset := reserve) (Nat.le_refl _) fits hit
  have slot : registerRegion t .rsp sb = MemoryRegion.mk (stackPtr s-BitVec.ofNat 64 reserve).toNat sb := by
    change MemoryRegion.mk (stackPtr t).toNat sb = _
    rw [rsp]
  have watched := ownedRegisterCovers w v rc ep call fp src (child := t) (reg := .rsp) (bytes := sb)
    (by rwa [slot]) (fun a hit => stack a (inStack a (slot ▸ hit)))
  constructor
  · intro a; cases a
    · exact pre.inputBounded
    · exact rhsBound
    · exact bounded
    · exact pre.outputBounded
  · intro a; cases a
    · exact pre.inputAllocated
    · exact rhsAlloc
    · exact fun a ha => pre.stack.2.1 a (inStack _ ha)
    · exact pre.outputAllocated
  · intro a; cases a
    · exact left
    · exact right
    · exact slot ▸ watched
    · exact ownedRegisterCovers w v rc ep call fp src pre.outputBounded output
  · intro a edit; cases a
    · contradiction
    · contradiction
    · exact stack_buffer_writable pre.stack (pre.avoids _ (by simp)) (fun _ h => h)
        (offset := reserve) (Nat.le_refl _) fits scratchPositive
    · exact ScalarFrame.output_writable pre outPositive (fun _ h => h)
  · intro a edit i hi; cases a
    · contradiction
    · contradiction
    · exact stack _ (inStack _ (memoryRegion_contains_add bounded (Nat.le_refl _) (Nat.le_refl _) hi))
    · exact output _ (memoryRegion_contains_add pre.outputBounded (Nat.le_refl _) (Nat.le_refl _) hi)

end ProvableZdr.Gate.CryptoBridge.P256Body.FieldWalk
