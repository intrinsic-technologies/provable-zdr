import ProvableZdr.Gate.CryptoBridge.Walk.FieldBuffers
import P256.Proofs.Sec1.Decompress.Convert.Precondition

namespace ProvableZdr.Gate.CryptoBridge.P256Body.Sec1.Coordinate
open Proof Proof.Crypto Spec Spec.Gate Prelude X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open P256.Proofs.Program P256.Proofs.Sec1.Decompress.Convert P256.Proofs.Common.Instructions
attribute [local instance] bodyBindings

inductive Area where | stack | input | right | modulus | output
  deriving DecidableEq

def Area.base (s : RamState) : Area → BitVec 64
  | .stack => stackPtr s - 160
  | .input => s.regValue .rsi
  | .right => s.regValue .rdx
  | .modulus => s.regValue .rcx
  | .output => s.regValue .rdi

def Area.size : Area → Nat
  | .stack => 168
  | .input | .right | .modulus => 32
  | .output => 32

def Area.region (s : RamState) (a : Area) : MemoryRegion := ⟨(a.base s).toNat,a.size⟩
def Area.writes : Area → Bool | .stack | .output => true | _ => false

theorem area_stack {s : RamState} (stack : Stack.Valid s 160) : Area.stack.region s = Stack.region s 160 := by
  have sp := stack_sub_toNat stack (offset := 160) (Nat.le_refl _)
  have bounds := stack_bounds stack
  change MemoryRegion.mk (stackPtr s-BitVec.ofNat 64 160).toNat 168 =
    ⟨(stackPtr s).toNat-160,(stackPtr s).toNat+8-((stackPtr s).toNat-160)⟩
  rw [sp,show (stackPtr s).toNat+8-((stackPtr s).toNat-160) = 168 by omega]

structure Memory {w : Wrapper} {e : Edge} {initial} (v : EntryView e.after initial) (s : RamState) : Prop where
  bounded : ∀ a : Area, (a.region s).Bounded
  allocated : ∀ a : Area, (a.region s).Allocated s.external
  covers : ∀ a : Area, v.Covers (a.region s)
  writable : ∀ a : Area, a.writes = true → CrossPageStore.Writable s (a.base s) a.size
  owned : ∀ a : Area, a.writes = true → ∀ i < a.size, p256Owned w e (a.base s + BitVec.ofNat 64 i).toNat

theorem operandMemory {w : Wrapper} {h e ret state initial f g n m s}
    (v : EntryView e.after initial) (rc : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall (operation w).2.image e ret) (fp : Footprint v (operation w).2.image)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (pre : Pre s (returnBoundary initial))
    (reads : ∀ region ∈ [registerRegion s .rsi 32,registerRegion s .rdx 32,registerRegion s .rcx 32], v.Covers region)
    (owned : ∀ addr, (registerRegion s .rdi 32).Contains addr ∨ (Stack.region s 160).Contains addr → p256Owned w e addr) :
    Memory (w := w) v s := by
  have bounds : ∀ a : Area, (a.region s).Bounded := by
    intro a; cases a
    · rw [area_stack pre.stack]; exact pre.stack.1
    · exact pre.inputBounded
    · exact pre.montgomery.rightBounded
    · exact pre.montgomery.modulusBounded
    · exact pre.outputBounded
  have contains {a : Area} (write : a.writes = true) {addr} (hit : (a.region s).Contains addr) : p256Owned w e addr := by
    cases a <;> try contradiction
    · exact owned addr (.inr ((area_stack pre.stack) ▸ hit))
    · exact owned addr (.inl hit)
  refine ⟨bounds,?_,?_,?_,?_⟩
  · intro a; cases a
    · rw [area_stack pre.stack]; exact pre.stack.2.1
    · exact pre.inputAllocated
    · exact pre.montgomery.rightAllocated
    · exact pre.montgomery.modulusAllocated
    · exact pre.outputAllocated
  · intro a
    by_cases writable : a.writes = true
    · intro i
      have low : (a.base s).toNat + a.size < 2^32 := bounds a
      have small : i.val < a.size := i.isLt
      change v.watch (BitVec.ofNat 64 ((a.base s).toNat+i.val))
      have loc : (BitVec.ofNat 64 ((a.base s).toNat+i.val)).toNat = (a.base s).toNat+i.val :=
        Nat.mod_eq_of_lt (by omega)
      apply ScalarStore.watchFootprint fp src (keyResidentAtEntry w v rc ep call fp)
      · rw [loc]; omega
      · rw [loc]; apply contains writable
        change (a.base s).toNat ≤ _ ∧ _ < (a.base s).toNat+a.size
        omega
    · cases a <;> try contradiction
      · exact reads (registerRegion s .rsi 32) (by simp)
      · exact reads (registerRegion s .rdx 32) (by simp)
      · exact reads (registerRegion s .rcx 32) (by simp)
  · intro a edit; cases a <;> try contradiction
    · exact stack_buffer_writable pre.stack (pre.avoids _ (by simp)) (fun _ h => h)
        (offset := 160) (Nat.le_refl _) (by decide) (by decide)
    · exact ScalarFrame.output_writable pre.toCalleePre (by decide) (fun _ h => h)
  · intro a write i hi
    exact contains write (memoryRegion_contains_add (bounds a) (Nat.le_refl _) (Nat.le_refl _) hi)

end ProvableZdr.Gate.CryptoBridge.P256Body.Sec1.Coordinate
