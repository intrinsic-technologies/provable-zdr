import ProvableZdr.Mallocng.Malloc.SizeStores
import ProvableZdr.Llama2c.Img.Evals191

namespace ProvableZdr.Mallocng.AllocSlot
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (Regs word)
open Malloc (slotHeader)
set_option maxHeartbeats 600000

def NestedSizeKept (v w : Regs) : Prop := ∀ j (hj : j<Reg.count), j≠0 → j≠1 → j≠7 → j≠11 →
  j≠19 → j≠20 → j≠21 → w[j]=v[j]

theorem NestedSizeKept.word {v w : Regs} (h : NestedSizeKept v w) (j : Nat) (hj : j<Reg.count := by decide)
    (a0 : j≠0 := by decide) (a1 : j≠1 := by decide) (a7 : j≠7 := by decide) (a11 : j≠11 := by decide)
    (zf : j≠19 := by decide)
    (sf : j≠20 := by decide) (of_ : j≠21 := by decide) :
    word w j hj=word v j hj := congrArg (Value.get 64) (h j hj a0 a1 a7 a11 zf sf of_)

/-- The nested enframe reads the saved 32-bit request and writes the parent
slot's index and displacement before choosing the reserve encoding. -/
theorem b122_header (v : Regs) (m : KernelData) (s : List (Frame KernelData)) (p base end_ : BitVec 64)
    (r req : BitVec 32) (idx : BitVec 8) (off : BitVec 16)
    (ptr : word v 6=p) (stop : word v 10=end_) (index : (word v 1).setWidth 8=idx)
    (reqR : Readable m (word v 4+16) 4) (request : memLoad m (word v 4+16) 32=req)
    (backR : Readable m (word v 7+16) 8) (back : memLoad m (word v 7+16) 64=base)
    (offset : ((p-base-16) >>> 4).setWidth 16=off) (reserve : (end_-p).setWidth 32-req=r)
    (w8 : Writable image.code m (p-3) 1) (w16 : Writable image.code m (p-2) 2) :
    ∃ w, (blk 122 Fn.alloc_slot.b122 v m s).blockStep image=.next
        (if r=0 then blk 125 Fn.alloc_slot.b125 w (slotHeader m p idx off) s
          else blk 123 Fn.alloc_slot.b123 w (slotHeader m p idx off) s) ∧
      word w 7=0 ∧ (word w 1).setWidth 32=r ∧ (word w 0).setWidth 8=idx ∧ NestedSizeKept v w := by
  have zero : (((end_-p).setWidth 32 == req)=true) ↔ r=0 := by rw [beq_iff_eq,←reserve];bv_omega
  have second := w16.memStore (p-3) idx
  unfold word at ptr stop index reqR request backR back
  rw [Thread.blockStep_enter func_alloc_slot,Fn.alloc_slot.b122_eval]
  simp only [ptr,stop,index,reqR,request,backR,back,offset,w8,second,Refine.subSpec_ZF,zero,reserve,↓reduceIte]
  split
  all_goals
    refine ⟨?_,?jump,?di,?rVal,?lowVal,?keep⟩
    case jump => alloc_slot_jump
    case di => rfl
    case rVal => change (r.setWidth 64).setWidth 32 = r; simp
    case lowVal => change ((Value.get 64 v[1]).setWidth 32 |>.setWidth 64 |>.setWidth 8) = idx; simpa using index
    case keep => alloc_slot_regs

end ProvableZdr.Mallocng.AllocSlot
