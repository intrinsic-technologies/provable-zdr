import ProvableZdr.Mallocng.AllocSlot.InitFields
import ProvableZdr.Llama2c.Img.Evals182

namespace ProvableZdr.Mallocng.AllocSlot
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (Regs word KeptBytes)

/-- Value stored in the map-length field before initializing the class and index. -/
def mappedWord (pages : Nat) (old : BitVec 64) : BitVec 64 :=
  BitVec.ofNat 64 (4096*pages) ||| (old &&& 4095)

theorem mappedWord_pages (pages : Nat) (old : BitVec 64) (sc last : Nat) (cls : sc<64) (idx : last<32) :
    (mappedWord pages old).extractLsb' 16 48 = (groupWord sc last pages).extractLsb' 16 48 := by
  rw [← groupWord_upper (pages:=pages) cls idx,Nat.mul_comm pages 4096,mappedWord]
  generalize BitVec.ofNat 64 (4096*pages) = x
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have mask := (show ∀ j, j<48 → (4095:BitVec 64).getLsbD (16+j)=false by decide) i hi
  simp only [BitVec.getLsbD_extractLsb',BitVec.getLsbD_or,BitVec.getLsbD_and,mask,Bool.and_false,Bool.or_false]

private theorem pageMask (pages : Nat) (old : BitVec 64) :
    BitVec.ofNat 64 (4096*pages) &&& 18446744073709547520 ||| ((old.setWidth 32 &&& 4095).setWidth 64)
      = mappedWord pages old := by
  have align : BitVec.ofNat 64 (4096*pages) = (BitVec.ofNat 64 pages <<< 12) := by
    rw [BitVec.shiftLeft_eq_mul_twoPow,Nat.mul_comm,BitVec.ofNat_mul]
    rfl
  rw [mappedWord,align]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases low : i<12
  · have a := (show ∀ i, i<12 → (18446744073709547520:BitVec 64).getLsbD i=false ∧
        (4095:BitVec 32).getLsbD i=true ∧ (4095:BitVec 64).getLsbD i=true by decide) i low
    simp only [BitVec.getLsbD_or,BitVec.getLsbD_and,BitVec.getLsbD_setWidth,BitVec.getLsbD_shiftLeft,a.1,a.2.1,a.2.2,hi,low,show i<32 by omega,decide_true,Bool.true_and,Bool.and_true,Bool.and_false,Bool.not_true,Bool.false_and,Bool.false_or]
  · have a := (show ∀ i, i<64 → 12≤i → (18446744073709547520:BitVec 64).getLsbD i=true ∧
        (4095:BitVec 32).getLsbD i=false ∧ (4095:BitVec 64).getLsbD i=false by decide) i hi (by omega)
    simp only [BitVec.getLsbD_or,BitVec.getLsbD_and,BitVec.getLsbD_setWidth,a.1,a.2.1,a.2.2,Bool.and_false,Bool.and_true,Bool.or_false]

/-- Block 67 stores the mmap length and computes the number of nominal
strides that fit in the first page after its sixteen-byte group header. -/
theorem b67_mapped (v : Regs) (m : KernelData) (s : List (Frame KernelData)) (addr : BitVec 64)
    (pages stride count : Nat) (stridePos : 0<stride) (strideFits : stride<2^64)
    (ptr : word v 5=addr) (size : word v 10=BitVec.ofNat 64 (4096*pages))
    (arg : word v 13=BitVec.ofNat 64 stride) (cnt : word v 3=BitVec.ofNat 64 count)
    (rd : Readable m (addr+32) 8) (wr : Writable image.code m (addr+32) 8) :
    let z := memStore m (addr+32) (mappedWord pages (memLoad m (addr+32) 64))
    ∃ w, (blk 67 Fn.alloc_slot.b67 v m s).blockStep image = .next (blk 68 Fn.alloc_slot.b68 w z s) ∧
      word w 0 = BitVec.ofNat 64 (4080/stride) ∧
      word w 8 = ((BitVec.ofNat 64 count-1).setWidth 32).setWidth 64 ∧
      (∀ j (hj : j<Reg.count), j≠0 → j≠8 → j≠10 → w[j]=v[j]) := by
  dsimp only
  have natv : (BitVec.ofNat 64 stride).toNat=stride := Nat.mod_eq_of_lt strideFits
  have nz : BitVec.ofNat 64 stride ≠ 0 := by intro e; have := congrArg BitVec.toNat e; change (BitVec.ofNat 64 stride).toNat=0 at this; omega
  have ok : DivDefined ((0:BitVec 64) ++ (4080:BitVec 64)) (BitVec.ofNat 64 stride) := by
    refine ⟨nz,?_⟩
    change 4080/(BitVec.ofNat 64 stride).toNat<2^64
    rw [natv]; exact Nat.lt_of_le_of_lt (Nat.div_le_self ..) (by decide)
  simp only [word] at ptr size arg cnt
  rw [Thread.blockStep_enter func_alloc_slot,Fn.alloc_slot.b67_eval]
  simp only [ptr,size,arg,cnt,ok,rd,wr,↓reduceIte,pageMask]
  refine ⟨?_,?jump,?q,?count,?kept⟩
  case jump => alloc_slot_jump
  case q =>
    change BitVec.ofNat 64 (4080/(BitVec.ofNat 64 stride).toNat) = _
    rw [natv]
  case count => rfl
  case kept => alloc_slot_regs

end ProvableZdr.Mallocng.AllocSlot
