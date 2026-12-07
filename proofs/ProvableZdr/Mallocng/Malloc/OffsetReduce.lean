import ProvableZdr.Mallocng.Malloc.CycleStores
import ProvableZdr.Mallocng.AllocSlot.CycleOffset
import ProvableZdr.Llama2c.Img.Evals201

namespace ProvableZdr.Mallocng.Malloc
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (Regs word StepsLe)
open AllocSlot (cycleOffset slackMask)

set_option maxRecDepth 8192

def ReduceKeeps (v w : Regs) : Prop := ∀ i (hi : i < Reg.count),
  i ≠ 1 → i ≠ 2 → i ≠ 8 → i ≠ 16 → w[i] = v[i]

private theorem extendByte : ∀ a, a<256 → (BitVec.ofNat 32 a).signExtend 64 = BitVec.ofNat 64 a := by decide +kernel

private theorem atMost {a slack : Nat} (byte : a<256) (bounded : slack<2^64) :
    (!(cmpSpec (BitVec.ofNat 64 slack) ((BitVec.ofNat 32 a).signExtend 64)).CF) = true ↔ a ≤ slack := by
  simp only [extendByte a byte,Refine.cmpSpec_CF,BitVec.toNat_ofNat,Nat.mod_eq_of_lt bounded,
    Nat.mod_eq_of_lt (by omega : a<2^64),Bool.not_eq_true',decide_eq_false_iff_not,Nat.not_lt]

theorem b60_offsetWithin (v : Regs) (m : KernelData) (s : List (Frame KernelData)) (a slack : Nat)
    (byte : a<256) (bounded : slack<2^64) (off : (word v 2).setWidth 32=BitVec.ofNat 32 a)
    (room : word v 7=BitVec.ofNat 64 slack) :
    ∃ w, (blk 60 Fn.__libc_malloc_impl.b60 v m s).blockStep image = .next
      (if a≤slack then blk 64 Fn.__libc_malloc_impl.b64 w m s else blk 61 Fn.__libc_malloc_impl.b61 w m s) ∧
      word w 1 = word v 1 ∧ word w 2 = word v 2 ∧ ReduceKeeps v w := by
  unfold word at off room
  rw [Thread.blockStep_enter func_malloc,Fn.__libc_malloc_impl.b60_eval]
  simp only [off,room,atMost byte bounded]
  split
  all_goals
    refine ⟨?_,?jump,?remain,?offset,?keep⟩
    case jump => malloc_jump
    case remain => rfl
    case offset => rfl
    case keep => alloc_slot_regs

private def offsetMask (half slack : BitVec 64) : BitVec 32 :=
  let m := half ||| slack
  let m := m ||| m >>> 2
  (m ||| m >>> 4).setWidth 32

private theorem offsetMask_eq : ∀ s, s<256 →
    offsetMask (BitVec.ofNat 64 (s/2)) (BitVec.ofNat 64 s) = BitVec.ofNat 32 (slackMask s) := by decide +kernel

private theorem andBytes (a b : Nat) :
    BitVec.ofNat 32 a &&& BitVec.ofNat 32 b = BitVec.ofNat 32 (a &&& b) := by
  exact (BitVec.ofNat_and).symm

/-- Apply the shift-and-OR mask once when the raw byte exceeds the available slack. -/
theorem b61_maskOffset (v : Regs) (m : KernelData) (s : List (Frame KernelData)) (a slack : Nat)
    (byte : a<256) (large : slack<a) (off : (word v 2).setWidth 32=BitVec.ofNat 32 a)
    (room : word v 7=BitVec.ofNat 64 slack) (half : word v 1 >>> 5 = BitVec.ofNat 64 (slack/2)) :
    let d := a &&& slackMask slack
    ∃ w, (blk 61 Fn.__libc_malloc_impl.b61 v m s).blockStep image = .next
      (if d≤slack then blk 64 Fn.__libc_malloc_impl.b64 w m s else blk 62 Fn.__libc_malloc_impl.b62 w m s) ∧
      (word w 2).setWidth 32 = BitVec.ofNat 32 d ∧ ReduceKeeps v w := by
  let d := a &&& slackMask slack
  have small : d<256 := Nat.lt_of_le_of_lt Nat.and_le_left byte
  have branch := atMost (a:=a &&& slackMask slack) small (by omega : slack<2^64)
  have mask := offsetMask_eq slack (by omega)
  unfold offsetMask at mask
  unfold word at off room half
  rw [Thread.blockStep_enter func_malloc,Fn.__libc_malloc_impl.b61_eval]
  simp only [half,room,off,mask,andBytes,branch]
  split
  all_goals
    refine ⟨?_,?jump,?offset,?keep⟩
    case jump => malloc_jump
    case offset => change ((BitVec.ofNat 32 d).setWidth 64).setWidth 32 = BitVec.ofNat 32 d; simp
    case keep => alloc_slot_regs

/-- The masked value exceeds the slack by at most one full span. Subtracting
that span takes the successful assertion edge. -/
theorem b62_subOffset (v : Regs) (m : KernelData) (s : List (Frame KernelData)) (d slack : Nat)
    (byte : d<256) (large : slack<d) (fits : d-(slack+1)≤slack)
    (off : (word v 2).setWidth 32=BitVec.ofNat 32 d) (room : word v 7=BitVec.ofNat 64 slack) :
    ∃ w, (blk 62 Fn.__libc_malloc_impl.b62 v m s).blockStep image = .next (blk 64 Fn.__libc_malloc_impl.b64 w m s) ∧
      (word w 2).setWidth 32 = BitVec.ofNat 32 (d-(slack+1)) ∧ ReduceKeeps v w := by
  let e := d-(slack+1)
  have sub : BitVec.ofNat 32 d-(BitVec.ofNat 64 slack).setWidth 32-1=BitVec.ofNat 32 e := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub,BitVec.toNat_ofNat,BitVec.toNat_setWidth,show (1:BitVec 32).toNat=1 from rfl]
    dsimp only [e]; omega
  have branch := (atMost (by dsimp [e]; omega : e<256) (by omega : slack<2^64)).2 fits
  unfold word at off room
  rw [Thread.blockStep_enter func_malloc,Fn.__libc_malloc_impl.b62_eval]
  simp only [room,off,sub,branch,↓reduceIte]
  refine ⟨?_,?jump,?offset,?keep⟩
  case jump => malloc_jump
  case offset => change ((BitVec.ofNat 32 e).setWidth 64).setWidth 32 = _; simp [e]
  case keep => alloc_slot_regs

end ProvableZdr.Mallocng.Malloc
