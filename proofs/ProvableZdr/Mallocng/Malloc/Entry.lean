import ProvableZdr.Mallocng.Malloc.Return
import ProvableZdr.Llama2c.Img.Evals194

namespace ProvableZdr.Mallocng.Malloc
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (Regs word Call KeptBytes NumDisjoint savedControls StepsLe)
open ProvableZdr.Llama2c.StackWords
open AllocSlot (spills saved SavedWords)

/-- A caller's positive stack offset and width lie in its heap-call scratch. -/
theorem stack_within {c args m depth i n request} (hp : HeapPre c args m depth request) (size : n≤i) (le : i≤depth) :
    Within (c.call.rsp-BitVec.ofNat 64 i,n) (scratchBase c depth,depth) := by
  have low := hp.stack.1
  simp only [Within,scratchBase,ProvableZdr.Llama2c.rsp_sub_toNat low,ProvableZdr.Llama2c.rsp_sub_toNat (Nat.le_trans le low)]
  omega

/-- A public heap call's saved words, including its return address. -/
theorem stack_words {c depth request} (hp : HeapPre c c.call.args c.call.mem depth request) (n : Nat) (bound : 8*n≤depth) :
    Room n c.call := by
  have loc (i : Fin (n+1)) : (slot c.call i).toNat=c.call.rsp.toNat-8*i.val :=
    ProvableZdr.Llama2c.rsp_sub_toNat (Nat.le_trans (by have := i.isLt; omega) hp.stack.1)
  have sub (i : Fin (n+1)) (nz : i≠0) : Within (slot c.call i,8) (scratchBase c depth,depth) := by
    have pos : i.val≠0 := fun eq => nz (Fin.ext eq)
    exact stack_within hp (by omega) (by have := i.isLt; omega)
  have read (i : Fin (n+1)) : Readable c.call.mem (slot c.call i) 8 := by
    by_cases z : i=0
    · subst i; simpa [slot] using hp.ret.1
    · exact hp.stack.2.1.sub (sub i z).1 (sub i z).2
  refine ⟨read,fun i nz => ?_,fun i j ne => hp.inj.apart (read i).1 (read j).1 ?_⟩
  · rw [← ProvableZdr.Llama2c.image_code,← hp.code]
    exact hp.stack.2.2.sub (sub i nz).1 (sub i nz).2
  · have nx : i.val≠j.val := fun eq => ne (Fin.ext eq)
    have hi := i.isLt
    have hj := j.isLt
    have low := hp.stack.1
    simp only [NumDisjoint,loc]; omega

def requestMax : Nat := 9223372036854771710

/-- Six real pushes precede either the excessive-size error or the size-class dispatch. -/
theorem malloc_entry (c : Call) (st : List (Frame KernelData)) (room : Room 6 c) :
    ∃ u, (blk 0 Fn.__libc_malloc_impl.b0 c.args c.mem st).blockStep image = .next
      (if requestMax<(word c.args 7).toNat then blk 21 Fn.__libc_malloc_impl.b21 u (saved c) st
        else blk 1 Fn.__libc_malloc_impl.b1 u (saved c) st) ∧
      word u 4=c.rsp-72 ∧ (∀ i (hi:i<Reg.count), i≠0 → i≠4 → i≠16 → u[i]=c.args[i]) := by
  have wr (n : Nat) (i : Fin 7) (hi : i≠0) : Writable image.code (save c ((spills c).take n) c.mem) (slot c i) 8 :=
    (save_kept c ((spills c).take n) c.mem).writable (room.write i hi)
  rw [Thread.blockStep_enter func_malloc,Fn.__libc_malloc_impl.b0_eval]
  erw [ite_eq_left (wr 0 1 (by decide)),ite_eq_left (wr 1 2 (by decide)),ite_eq_left (wr 2 3 (by decide)),
    ite_eq_left (wr 3 4 (by decide)),ite_eq_left (wr 4 5 (by decide)),ite_eq_left (wr 5 6 (by decide))]
  simp only [Refine.cmpSpec_CF,decide_eq_true_eq]
  simp only [word,show (9223372036854771710 : BitVec 64).toNat = requestMax from rfl]
  by_cases test : requestMax < (Value.get 64 c.args[7]).toNat <;> simp only [test,↓reduceIte]
  all_goals
    refine ⟨?_,?jump,?sp,?keep⟩
    case jump => malloc_jump
    case sp => rfl
    case keep => alloc_slot_regs

/-- The grouped path is exclusive of requests at or above musl's mmap threshold. -/
theorem b1_dispatch (v : Regs) (m : KernelData) (st : List (Frame KernelData)) :
    ∃ u, (blk 1 Fn.__libc_malloc_impl.b1 v m st).blockStep image = .next
      (if mmapThreshold≤(word v 7).toNat then blk 24 Fn.__libc_malloc_impl.b24 u m st else blk 2 Fn.__libc_malloc_impl.b2 u m st) ∧
      word u 5=word v 7 ∧ (∀ i (hi:i<Reg.count), i≠5 → i≠16 → i≠19 → u[i]=v[i]) := by
  have branch (x : BitVec 64) : (!((cmpSpec x 131051).CF || (cmpSpec x 131051).ZF)) = true ↔ mmapThreshold≤x.toNat := by
    rw [Refine.cmpSpec_CF,cmpSpec_ZF]
    have z : (x == (131051:BitVec 64)) = decide (x.toNat=131051) := by
      apply Bool.eq_iff_iff.mpr
      rw [beq_iff_eq,decide_eq_true_eq,← BitVec.toNat_inj]
      rfl
    rw [z]
    change (!(decide (x.toNat<131051) || decide (x.toNat=131051))) = true ↔ 131052≤x.toNat
    by_cases lt : x.toNat<131051 <;> by_cases eq : x.toNat=131051 <;> simp [lt,eq] <;> omega
  rw [Thread.blockStep_enter func_malloc,Fn.__libc_malloc_impl.b1_eval]
  simp only [branch]
  unfold word
  split
  all_goals
    refine ⟨?_,?jump,?ax,?keep⟩
    case jump => malloc_jump
    case ax => rfl
    case keep => alloc_slot_regs

end ProvableZdr.Mallocng.Malloc
