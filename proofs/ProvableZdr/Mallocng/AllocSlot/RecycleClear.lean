import ProvableZdr.Llama2c.Img.Evals188
import ProvableZdr.Mallocng.AllocSlot.MapBranch
import ProvableZdr.Mallocng.NtfRelease
import ProvableZdr.Llama2c.Img.Evals186

namespace ProvableZdr.Mallocng.AllocSlot
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (AllInjective KeptBytes Regs word)

def clearUnused (m : KernelData) (a : BitVec 64) : KernelData :=
  memStore (memStore (memStore m (a+32) (0:BitVec 64)) a (0:BitVec 128)) (a+16) (0:BitVec 128)

theorem clearUnused_kept (m : KernelData) (a : BitVec 64) :
    KeptBytes m (clearUnused m a) [(a+32,8),(a,16),(a+16,16)] :=
  ((KeptBytes.store m (a+32) (0:BitVec 64)).trans (KeptBytes.store _ a (0:BitVec 128))).trans (KeptBytes.store _ _ _)

/-- An issued, unused meta can be zeroed in the order used by mallocng
without changing any other heap field or allocation. -/
theorem clearUnused_inv {E H m a} (inv : HeapInv E m H) (inj : AllInjective m)
    (issued : H.Issued a) (fresh : a∉H.metaAddrs++H.freeAddrs) : HeapInv E (clearUnused m a) H := by
  let kept := clearUnused_kept m a
  have lo := inv.1.layout.unused_low issued fresh
  refine ⟨inv.1,inv.2.1.frame inj kept ?_,inv.2.2.of_kept kept⟩
  intro w hw
  have sub : Within w (a,metaBytes) := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl|rfl|rfl
    · exact struct_sub lo (o:=32) (n:=8) (by decide)
    · exact ⟨Nat.le_refl _,by dsimp [metaBytes]; omega⟩
    · exact struct_sub lo (o:=16) (n:=16) (by decide)
  exact ⟨Nat.le_trans sub.2 lo,fun f hf => NumDisjoint.within ⟨Nat.le_refl _,Nat.le_refl _⟩ sub
    (inv.1.layout.unused_apart issued fresh hf)⟩

private theorem pc96 : place_alloc_slot.pc Fn.alloc_slot.code 400+7+
    BitVec.signExtend 64 (place_alloc_slot.rel32 Fn.alloc_slot.code 9)=ctxAddr+16 := by decide +kernel

private theorem pc106 : place_alloc_slot.pc Fn.alloc_slot.code 470+7+
    BitVec.signExtend 64 (place_alloc_slot.rel32 Fn.alloc_slot.code 14)=ctxAddr+16 := by decide +kernel

set_option maxHeartbeats 650000 in
/-- Both failure branches clear the issued meta and read the free-ring head. -/
theorem recycleClearFrom (nested : Bool) {E H m a} (v : Regs) (s : List (Frame KernelData)) (inv : HeapInv E m H) (inj : AllInjective m)
    (issued : H.Issued a) (fresh : a∉H.metaAddrs++H.freeAddrs) (code : E.code=image.code) (ptr : word v 5=a) :
    let z := clearUnused m a
    ∃ w, (if nested then blk 106 Fn.alloc_slot.b106 v m s else blk 96 Fn.alloc_slot.b96 v m s).blockStep image=.next
      (if H.freeHead=0 then (if nested then blk 109 Fn.alloc_slot.b109 w z s else blk 97 Fn.alloc_slot.b97 w z s) else blk 107 Fn.alloc_slot.b107 w z s) ∧
      word w 0=H.freeHead ∧ (∀ i (hi : i<Reg.count), i≠0 → i≠19 → i≠23 → w[i]=v[i]) := by
  intro z
  have mem := (clearUnused_inv inv inj issued fresh).2.1
  have hfh : HeapState.ctxField 16 8 H.freeHead∈H.fields := HeapState.ctx_mem_fields (by unfold HeapState.ctxFields; simp)
  have rd : Readable z (ctxAddr+16) 8 := (mem.fields _ hfh).1
  have value : memLoad z (ctxAddr+16) 64=H.freeHead := (mem.fields _ hfh).2.trans (BitVec.setWidth_eq _)
  have lo := inv.1.layout.unused_low issued fresh
  have wr := (inv.2.1.unused_rw inv.1.layout issued fresh).2
  rw [code] at wr
  have w32 := struct_sub lo (o:=32) (n:=8) (by decide)
  have w16 := struct_sub lo (o:=16) (n:=16) (by decide)
  have wr1 : Writable image.code m (a+32) 8 := wr.sub w32.1 w32.2
  have wr2 : Writable image.code (memStore m (a+32) (0:BitVec 64)) a 16 :=
    (wr.sub (Nat.le_refl _) (show a.toNat+16≤a.toNat+metaBytes by dsimp [metaBytes]; omega)).memStore _ _
  have wr3 : Writable image.code (memStore (memStore m (a+32) (0:BitVec 64)) a (0:BitVec 128)) (a+16) 16 :=
    ((wr.sub w16.1 w16.2).memStore _ _).memStore _ _
  simp only [word] at ptr
  change Readable (clearUnused m a) _ _ at rd
  dsimp only [z,clearUnused] at value rd
  cases nested <;> simp only [Bool.false_eq_true,↓reduceIte] <;> rw [Thread.blockStep_enter func_alloc_slot]
  all_goals first | rw [Fn.alloc_slot.b96_eval] | rw [Fn.alloc_slot.b106_eval]
  all_goals simp only [ptr,pc96,pc106,wr1,wr2,wr3,rd,value,↓reduceIte,Ntf.test_zf]
  all_goals by_cases empty : H.freeHead=0
  all_goals
    simp only [empty,decide_true,decide_false,Bool.not_true,Bool.not_false,Bool.false_eq_true,↓reduceIte]
    refine ⟨?_,?jump,?head,?keep⟩
    case jump => alloc_slot_jump
    case head => rfl
    case keep => alloc_slot_regs

/-- Block 96 clears all forty bytes and reads the free-meta head. Both exits
preserve the callee saves, controls and direction flag. -/
theorem b96_recycle {E H m a} (v : Regs) (s : List (Frame KernelData)) (inv : HeapInv E m H) (inj : AllInjective m)
    (issued : H.Issued a) (fresh : a∉H.metaAddrs++H.freeAddrs) (code : E.code=image.code) (ptr : word v 5=a) :
    let z := clearUnused m a
    ∃ w, (blk 96 Fn.alloc_slot.b96 v m s).blockStep image=.next
      (if H.freeHead=0 then blk 97 Fn.alloc_slot.b97 w z s else blk 107 Fn.alloc_slot.b107 w z s) ∧
      word w 0=H.freeHead ∧ (∀ i (hi : i<Reg.count), i≠0 → i≠19 → i≠23 → w[i]=v[i]) :=
  recycleClearFrom false v s inv inj issued fresh code ptr

end ProvableZdr.Mallocng.AllocSlot
