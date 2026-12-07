import ProvableZdr.Llama2c.Img.Evals189
import ProvableZdr.Mallocng.AllocSlot.RecycleModel
import ProvableZdr.Llama2c.Img.Evals188

namespace ProvableZdr.Mallocng.AllocSlot
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (AllInjective KeptBytes NumDisjoint Regs word)

private theorem pc97 : place_alloc_slot.pc Fn.alloc_slot.code 405+7+
    BitVec.signExtend 64 (place_alloc_slot.rel32 Fn.alloc_slot.code 10)=ctxAddr+16 := by decide +kernel

private theorem pc109 : place_alloc_slot.pc Fn.alloc_slot.code 483+7+
    BitVec.signExtend 64 (place_alloc_slot.rel32 Fn.alloc_slot.code 15)=ctxAddr+16 := by decide +kernel

set_option maxHeartbeats 650000 in
theorem emptyFreeFrom (nested : Bool) {E H m a} (v : Regs) (s : List (Frame KernelData)) (inv : HeapInv E m H)
    (code : E.code=image.code) (issued : H.Issued a) (fresh : a∉H.metaAddrs++H.freeAddrs) (empty : H.frees=[])
    (ptr : word v 5=a) (rd : Readable m (word v 4) 16) (align : (word v 4).toNat % 16=0)
    (spill : memLoad m (word v 4) 128=pairOf a) :
    ∃ w, (if nested then blk 109 Fn.alloc_slot.b109 v m s else blk 97 Fn.alloc_slot.b97 v m s).blockStep image=.next (blk 108 Fn.alloc_slot.b108 w (recycleQueue m H a) s) ∧
      ∀ i (hi : i<Reg.count), i≠(if nested then 27 else 26) → w[i]=v[i] := by
  have wr := (inv.2.1.unused_rw inv.1.layout issued fresh).2
  rw [code] at wr
  have wa : Writable image.code m a 16 := wr.sub (Nat.le_refl _) (by dsimp [metaBytes];omega)
  have counter := inv.2.1.ctxRW.2
  rw [code] at counter
  have wc : Writable image.code (memStore m a (pairOf a)) (ctxAddr+16) 8 := (counter.sub (by decide) (by decide)).memStore _ _
  simp only [word] at rd align spill ptr
  cases nested <;> simp only [Bool.false_eq_true,↓reduceIte] <;> rw [Thread.blockStep_enter func_alloc_slot]
  all_goals first | rw [Fn.alloc_slot.b97_eval] | rw [Fn.alloc_slot.b109_eval]
  all_goals simp only [rd,align,and_self,spill,ptr,pc97,pc109,wa,wc,↓reduceIte,recycleQueue,empty]
  all_goals exact ⟨_,by alloc_slot_jump,by alloc_slot_regs⟩

theorem b97_empty_free {E H m a} (v : Regs) (s : List (Frame KernelData)) (inv : HeapInv E m H)
    (code : E.code=image.code) (issued : H.Issued a) (fresh : a∉H.metaAddrs++H.freeAddrs) (empty : H.frees=[])
    (ptr : word v 5=a) (rd : Readable m (word v 4) 16) (align : (word v 4).toNat % 16=0)
    (spill : memLoad m (word v 4) 128=pairOf a) :
    ∃ w, (blk 97 Fn.alloc_slot.b97 v m s).blockStep image=.next (blk 108 Fn.alloc_slot.b108 w (recycleQueue m H a) s) ∧
      ∀ i (hi : i<Reg.count), i≠26 → w[i]=v[i] :=
  emptyFreeFrom false v s inv code issued fresh empty ptr rd align spill

theorem freeEnds_mem {H : HeapState} {f fs} (nonempty : H.frees=f::fs) :
    f.addr∈H.freeAddrs ∧ H.freeAddrs.getLastD 0∈H.freeAddrs := by
  unfold HeapState.freeAddrs; rw [nonempty]
  exact ⟨List.mem_cons_self,by rw [List.getLastD_eq_getLast?]; simp [List.getLast?_eq_some_getLast,List.getLast_mem]⟩

/-- In a nonempty free-meta ring the four writes insert the meta between
the old tail and head, also when the old ring was a singleton. -/
theorem b107_nonempty_free {E H m a f fs} (v : Regs) (s : List (Frame KernelData)) (inv : HeapInv E m H)
    (inj : AllInjective m) (code : E.code=image.code) (issued : H.Issued a) (fresh : a∉H.metaAddrs++H.freeAddrs)
    (nonempty : H.frees=f::fs) (ptr : word v 5=a) (head : word v 0=f.addr) :
    ∃ w, (blk 107 Fn.alloc_slot.b107 v m s).blockStep image=.next (blk 108 Fn.alloc_slot.b108 w (recycleQueue m H a) s) ∧
      ∀ i (hi : i<Reg.count), i≠0 → w[i]=v[i] := by
  let tail := H.freeAddrs.getLastD 0
  let m1 := memStore m (a+8) f.addr
  let m2 := memStore m1 a tail
  let m3 := memStore m2 (tail+8) a
  obtain ⟨hf,ht⟩ := freeEnds_mem nonempty
  have hd := List.mem_append_right H.metaAddrs hf
  have tl := List.mem_append_right H.metaAddrs ht
  have layout := inv.1.layout
  have ar := inv.2.1.unused_rw layout issued fresh
  have tr := HeapInv.struct_writable layout inv.2.1 tl
  have hr := HeapInv.struct_writable layout inv.2.1 hd
  rw [code] at ar tr hr
  have low := ar.1.1
  have tlo : tail.toNat+metaBytes≤Memory.userLimit := tr.1.1
  have a8 := struct_sub low (o:=8) (n:=8) (by decide)
  have t8 := struct_sub tlo (o:=8) (n:=8) (by decide)
  have slot : AreaSlot H a := by obtain ⟨A,ha,k,hk,e,_⟩ := issued; exact ⟨A,ha,k,hk,e⟩
  have apart (x : BitVec 64) (member : x∈H.metaAddrs++H.freeAddrs) : NumDisjoint (x,40) (a,40) :=
    layout.slots_disjoint (layout.areaSlot_of_issued member) slot (fun e => fresh (e ▸ member))
  have lowHead : Within (f.addr,8) (f.addr,40) := ⟨Nat.le_refl _,by dsimp;omega⟩
  have fprev : (⟨f.addr,8,f.prev⟩ : Field)∈H.fields := by
    unfold HeapState.fields HeapState.freeMetaFields
    simp only [List.mem_append]
    exact .inl (.inl (.inl (.inr (List.mem_flatMap.mpr ⟨f,nonempty ▸ List.mem_cons_self,by simp [HeapState.freeFieldsOf]⟩))))
  have prev := inv.2.1.fields _ fprev
  have oldHead : memLoad m f.addr 64=tail := (prev.2.trans (BitVec.setWidth_eq _)).trans (inv.1.free_head_prev nonempty)
  have k1 := KeptBytes.store m (a+8) f.addr
  have loadHead : memLoad m1 f.addr 64=tail := (k1.load_disj inj prev.1.1 (by
    intro w hw; obtain rfl := List.mem_singleton.mp hw
    exact ⟨Nat.le_trans a8.2 low,NumDisjoint.within lowHead a8 (apart _ hd)⟩)).trans oldHead
  have wa8 : Writable image.code m (a+8) 8 := ar.2.sub a8.1 a8.2
  have aLo : a.toNat+8≤a.toNat+metaBytes := by unfold metaBytes;omega
  have wa : Writable image.code m1 a 8 := (ar.2.sub (Nat.le_refl _) aLo).memStore _ _
  have wt : Writable image.code m2 (tail+8) 8 := ((tr.2.sub t8.1 t8.2).memStore _ _).memStore _ _
  have ra8 : Readable m3 (a+8) 8 := (((ar.1.sub a8.1 a8.2).memStore _ _).memStore _ _).memStore _ _
  have wh : Writable image.code m3 f.addr 8 := (((hr.2.sub lowHead.1 lowHead.2).memStore _ _).memStore _ _).memStore _ _
  have k23 : KeptBytes m1 m3 [(a,8),(tail+8,8)] :=
    (KeptBytes.store m1 a tail).trans (KeptBytes.store _ (tail+8) a)
  have loadNext : memLoad m3 (a+8) 64=f.addr := by
    refine (k23.load_disj (inj.of_space k1.space) wa8.1 ?_).trans (memLoad_memStore_kernel image.code _ _ (by decide) (by decide) _ wa8)
    intro w hw; rcases List.mem_cons.mp hw with rfl|h
    · have off : (a+8).toNat=a.toNat+8 := toNat_add_small (c:=8) (by unfold Memory.userLimit metaBytes at low;omega)
      exact ⟨Nat.le_trans aLo low,.inr (by dsimp;omega)⟩
    · obtain rfl := List.mem_singleton.mp h
      exact ⟨Nat.le_trans t8.2 tlo,NumDisjoint.within a8 t8 (apart _ tl).symm⟩
  have readHead : Readable m1 f.addr 8 := prev.1.memStore _ _
  simp only [word] at ptr head
  rw [Thread.blockStep_enter func_alloc_slot,Fn.alloc_slot.b107_eval]
  dsimp only [m1,m2,m3,tail] at readHead loadHead wa wt ra8 loadNext wh
  simp only [ptr,head,wa8,readHead,loadHead,wa,wt,ra8,loadNext,wh,↓reduceIte,recycleQueue,nonempty]
  exact ⟨_,by alloc_slot_jump,by alloc_slot_regs⟩

end ProvableZdr.Mallocng.AllocSlot
