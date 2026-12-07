import ProvableZdr.Mallocng.AllocSlot.BoundaryFields
import ProvableZdr.Mallocng.AllocSlot.MappedHeader

namespace ProvableZdr.Mallocng.AllocSlot
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (Regs word KeptBytes AllInjective NumDisjoint Range)

def nestedMark (m : KernelData) (addr p : BitVec 64) (hdr : BitVec 8) : KernelData :=
  let first := memStore m (p-3) hdr
  let pages := memStore first (addr+32) (mappedWord 0 (memLoad m (addr+32) 64))
  memStore pages (p-3) (hdr &&& 31 ||| 192)

theorem nestedMark_kept (m : KernelData) (addr p : BitVec 64) (hdr : BitVec 8) :
    KeptBytes m (nestedMark m addr p hdr) [(p-3,1),(addr+32,8),(p-3,1)] :=
  (KeptBytes.store m (p-3) hdr).trans ((KeptBytes.store _ _ _).trans (KeptBytes.store _ _ _))

/-- Block 125 writes the temporary size byte, clears the 52-bit map length,
retags the slot as group storage, and sets the first loop address and index. -/
theorem b125_nested (v : Regs) (m : KernelData) (s : List (Frame KernelData)) (addr p : BitVec 64)
    (hdr : BitVec 8) (inj : AllInjective m) (ptr : word v 6=p) (metaPtr : word v 5=addr)
    (value : (((word v 0).setWidth 32 &&& 31)+(word v 7).setWidth 32).setWidth 8=hdr)
    (hr : Readable m (p-3) 1) (hw : Writable image.code m (p-3) 1)
    (mr : Readable m (addr+32) 8) (mw : Writable image.code m (addr+32) 8)
    (apart : NumDisjoint (p-3,1) (addr+32,8)) :
    ∃ w, (blk 125 Fn.alloc_slot.b125 v m s).blockStep image=.next
        (blk 128 Fn.alloc_slot.b128 w (nestedMark m addr p hdr) s) ∧
      word w 0=0 ∧ word w 1=p+12 ∧ ∀ j (hj : j<Reg.count), j≠0 → j≠1 → w[j]=v[j] := by
  let k := KeptBytes.store m (p-3) hdr
  have eq := k.load_disj (a:=addr+32) (n:=64) inj mr.1 (by
    intro w hw'; obtain rfl := List.mem_singleton.mp hw'; exact ⟨hw.1,apart.symm⟩)
  let raw := mappedWord 0 (memLoad m (addr+32) 64)
  let a := memStore m (p-3) hdr
  let b := memStore a (addr+32) raw
  have rawEq : memLoad a (addr+32) 64 &&& 4095=raw := by rw [eq]; simp [raw,mappedWord]
  have kb : KeptBytes a b [(addr+32,8)] := .store _ _ _
  have hdrA : memLoad a (p-3) 8=hdr := memLoad_memStore_kernel image.code m (p-3) (by decide) (by decide) hdr hw
  have hdrB : memLoad b (p-3) 8=hdr := (kb.load_disj (inj.of_space k.space) hr.1 (by
    intro w hw'; obtain rfl := List.mem_singleton.mp hw'; exact ⟨mw.1,apart⟩)).trans hdrA
  have wr := k.writable mw
  have rB := kb.readable (k.readable hr)
  have wB := kb.writable (k.writable hw)
  dsimp only [a] at rawEq
  dsimp only [b,a] at rB wB hdrB
  have tag := (show ∀ h : BitVec 8, ((h.setWidth 32 &&& 31) ||| 4294967232).setWidth 8=h &&& 31 ||| 192 by decide) hdr
  unfold word at value ptr metaPtr
  rw [Thread.blockStep_enter func_alloc_slot,Fn.alloc_slot.b125_eval]
  simp only [ptr,metaPtr,value,hw,wr,rawEq,rB,wB,hdrB,tag,↓reduceIte]
  refine ⟨?_,?jump,?index,?first,?keep⟩
  case jump => alloc_slot_jump
  case index => rfl
  case first => rfl
  case keep => alloc_slot_regs

end ProvableZdr.Mallocng.AllocSlot
