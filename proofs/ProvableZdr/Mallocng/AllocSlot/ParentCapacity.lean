import ProvableZdr.Mallocng.AllocSlot.ParentStride
import ProvableZdr.Mallocng.NtfDequeue

namespace ProvableZdr.Mallocng.AllocSlot
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (Regs word)

def parentCapacity (sc : Nat) := 16*sizeClass sc-4

def capacityStore (v : Regs) (m : KernelData) (sc : Nat) :=
  memStore m (word v 4+16) (BitVec.ofNat 32 (parentCapacity sc))

private theorem capacity_val : ∀ k, k<48 →
    let x := ((BitVec.ofNat 16 (sizeClass k)).setWidth 32 <<< 4)-4
    x=BitVec.ofNat 32 (parentCapacity k) ∧ x.signExtend 64=BitVec.ofNat 64 (parentCapacity k) := by decide +kernel

private theorem addresses : ∀ k, k<48 →
    let x := (BitVec.ofNat 32 k).signExtend 64
    ctxAddr+(x <<< 3)+80=activeAddr k ∧ x <<< 1=BitVec.ofNat 64 (2*k) := by decide +kernel

/-- Read the recursive parent's active meta and overwrite the saved class with its full payload capacity. -/
theorem b103_capacity {E H m} (v : Regs) (fs : List (Frame KernelData)) {p : Meta}
    (sc : Nat) (cls : sc<48) (active : H.active sc=p.addr) (mem : HeapMem E m H)
    (classReg : (word v 7).setWidth 32=BitVec.ofNat 32 sc) (ctx : word v 15=ctxAddr)
    (base : word v 8=sizeClassesAddr) (wr : Writable image.code m (word v 4+16) 4)
    (f : MetaFacts (capacityStore v m sc) p) :
    let out := capacityStore v m sc
    ∃ w, (blk 103 Fn.alloc_slot.b103 v m fs).blockStep image=.next
      (if p.lastIdx=0 then blk 104 Fn.alloc_slot.b104 w out fs else blk 110 Fn.alloc_slot.b110 w out fs) ∧
      word w 6=BitVec.ofNat 64 (parentCapacity sc) ∧ word w 7=p.addr ∧ word w 8=sizeClassesAddr ∧
      word w 1=word v 1 ∧ word w 2=word v 2 ∧ word w 3=word v 3 ∧ word w 4=word v 4 ∧
      word w 5=word v 5 ∧ word w 12=word v 12 ∧ word w 13=word v 13 ∧ word w 14=word v 14 ∧
      word w 15=word v 15 ∧ w[22]=v[22] ∧ ProvableZdr.Llama2c.savedControls w=ProvableZdr.Llama2c.savedControls v := by
  intro out
  have ⟨ra,head⟩ := active_fact mem cls
  obtain ⟨rt,table⟩ := class_load mem sc cls
  obtain ⟨act,idx⟩ := addresses sc cls
  obtain ⟨val,signed⟩ := capacity_val sc cls
  have sx := val ▸ signed
  have rd : Readable out (p.addr+32) 1 := f.word.1.sub (Nat.le_refl _) (by omega)
  have byte := f.word8
  change memLoad out (p.addr+32) 8=p.word.setWidth 8 at byte
  unfold word at classReg ctx base wr
  rw [Thread.blockStep_enter func_alloc_slot,Fn.alloc_slot.b103_eval]
  simp only [classReg,ctx,base,act,idx,ra,head,active,rt,table,val,wr,↓reduceIte]
  change Readable (memStore m (Value.get 64 v[4]+16) (BitVec.ofNat 32 (parentCapacity sc))) (p.addr+32) 1 at rd
  change memLoad (memStore m (Value.get 64 v[4]+16) (BitVec.ofNat 32 (parentCapacity sc))) (p.addr+32) 8=_ at byte
  simp only [rd,byte,AllZero.lastIdx_ne,← show p.lastIdx=p.word.toNat % 32 from rfl,↓reduceIte]
  by_cases z : p.lastIdx=0
  all_goals
    simp only [z,decide_true,decide_false,Bool.not_true,Bool.not_false,Bool.false_eq_true,↓reduceIte]
    refine ⟨?_,?jump,?req,?ptr,?table,?keep⟩
    case jump => alloc_slot_jump
    case req => exact sx
    case ptr => rfl
    case table => exact base
    case keep => exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end ProvableZdr.Mallocng.AllocSlot
