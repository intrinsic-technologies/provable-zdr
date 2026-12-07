import ProvableZdr.Mallocng.Malloc.SizeStores
import ProvableZdr.Llama2c.Img.Evals202

namespace ProvableZdr.Mallocng.Malloc
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (Regs word KeptBytes)

set_option maxRecDepth 8192

/-- Registers carried through both the offset test and the three optional writes. -/
def CycleKeeps (v w : Regs) : Prop := ∀ i (hi : i < Reg.count),
  i ≠ 0 → i ≠ 2 → i ≠ 19 → w[i] = v[i]

def shiftedPtr (start : BitVec 64) (shift : Nat) := start + BitVec.ofNat 64 (16 * shift)

def shiftStore (m : KernelData) (start : BitVec 64) (shift : Nat) : KernelData :=
  let m := memStore m (start-2) (BitVec.ofNat 16 shift)
  let m := memStore m (start-3) (224 : BitVec 8)
  memStore m (shiftedPtr start shift-4) (0 : BitVec 8)

private theorem byteShift : ∀ a, a < 256 →
    ((BitVec.ofNat 32 a <<< 4).signExtend 64) = BitVec.ofNat 64 (16*a) := by decide +kernel

/-- A zero cycling offset goes directly to the normal header stores. -/
theorem b64_offset (v : Regs) (m : KernelData) (s : List (Frame KernelData)) (a : Nat)
    (bound : a < 256) (offset : (word v 2).setWidth 32 = BitVec.ofNat 32 a) :
    ∃ w, (blk 64 Fn.__libc_malloc_impl.b64 v m s).blockStep image = .next
      (if a=0 then blk 66 Fn.__libc_malloc_impl.b66 w m s else blk 65 Fn.__libc_malloc_impl.b65 w m s) ∧
      word w 0 = word v 0 ∧ word w 2 = word v 2 ∧ CycleKeeps v w := by
  have zero : ((BitVec.ofNat 32 a == 0) = true) ↔ a=0 := by
    rw [beq_iff_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat]
    change a % 4294967296 = 0 ↔ a=0
    omega
  unfold word at offset
  rw [Thread.blockStep_enter func_malloc, Fn.__libc_malloc_impl.b64_eval]
  simp only [offset, BitVec.and_self, Refine.testFlags_ZF, zero]
  split
  all_goals
    refine ⟨?_, ?jump, ?base, ?same, ?keep⟩
    case jump => malloc_jump
    case base => rfl
    case same => rfl
    case keep => alloc_slot_regs

/-- With a nonzero offset, write the forward displacement and old header marker,
then clear the permanent check byte of the shifted slot. -/
theorem b65_shift (v : Regs) (m : KernelData) (s : List (Frame KernelData)) (start : BitVec 64) (a : Nat)
    (bound : a < 256) (base : word v 0 = start) (offset : (word v 2).setWidth 32 = BitVec.ofNat 32 a)
    (w16 : Writable image.code m (start-2) 2) (w8 : Writable image.code m (start-3) 1)
    (check : Writable image.code m (shiftedPtr start a-4) 1) :
    ∃ w, (blk 65 Fn.__libc_malloc_impl.b65 v m s).blockStep image =
      .next (blk 66 Fn.__libc_malloc_impl.b66 w (shiftStore m start a) s) ∧
      word w 0 = shiftedPtr start a ∧ CycleKeeps v w := by
  have short := congrArg (BitVec.setWidth 16) offset
  simp only [BitVec.setWidth_setWidth_of_le _ (by decide : 16 ≤ 32),
    BitVec.setWidth_ofNat_of_le (by decide : 16 ≤ 32)] at short
  have mark := w8.memStore (start-2) (BitVec.ofNat 16 a)
  have zero := (check.memStore (start-2) (BitVec.ofNat 16 a)).memStore (start-3) (224 : BitVec 8)
  unfold shiftedPtr at zero
  unfold word at base offset short
  rw [Thread.blockStep_enter func_malloc, Fn.__libc_malloc_impl.b65_eval]
  simp only [base,offset,short,byteShift a bound,w16,mark,zero,↓reduceIte]
  refine ⟨?_, ?jump, ?atPtr, ?keep⟩
  case jump => malloc_jump
  case atPtr => rfl
  case keep => alloc_slot_regs

end ProvableZdr.Mallocng.Malloc
