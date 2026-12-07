import ProvableZdr.Mallocng.Public.Fresh
import ProvableZdr.Mallocng.Public.SlotMemory
import ProvableZdr.Mallocng.Calloc.Stack

namespace ProvableZdr.Mallocng.Malloc.Public
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (Regs word Range NumDisjoint KeptBytes)
open ProvableZdr.Llama2c.StackWords (save_kept)
open ProvableZdr.Llama2c.Calls (Window InWindow)
open AllocSlot hiding blk

/-- Block 131 saves its request and pushes its return address. The writes
preserve the public frame and prepare the callee up to its room premise. -/
theorem slot_meta_input {c sc d old v} (hp : HeapPre c c.call.args c.call.mem)
    (input : SlotInput c sc d) (needs : NeedsGroup c.H sc old) (regs : DequeuedRegs d sc v)
    (heap : HeapInv c.E (freshMem d old) (freshHeap c.H old)) :
    let m := freshMem d old
    Writable image.code m (word v 4+16) 8 ∧ Writable image.code m (word v 4-8) 8 ∧
    Readable m (sizeClassesAddr+(word v 14 <<< 1)) 2 ∧
    ∀ u, MetaCallRegs v m u →
      let ctx := {c with call := ⟨u,metaCallMem v m⟩, H := freshHeap c.H old, keep := metaKeep c}
      MetaPre ctx u (metaCallMem v m) ∧ MemoryState c (metaCallMem v m) ctx.H := by
  intro m
  let H := freshHeap c.H old
  have regions : H.regions=c.H.regions := by cases old <;> rfl
  have allocs : H.allocs=c.H.allocs := by cases old <;> rfl
  have base : H.dataBase=c.H.dataBase := by cases old <;> rfl
  have init : H.ctx.initDone=c.H.ctx.initDone := by cases old <;> rfl
  obtain ⟨W,body,writes,cold⟩ := fresh_prefix hp input needs
  have prologue := save_kept c.call (spills c.call) c.call.mem
  have initial := prologue.trans body
  have sp : word v 4=c.call.rsp-168 := by rw [regs.stack,input.rsp,BitVec.sub_sub]; rfl
  have a : word v 4+16=c.call.rsp-152 := by rw [sp]; bv_omega
  have b : word v 4-8=c.call.rsp-176 := by rw [sp,BitVec.sub_sub]; rfl
  have push := (KeptBytes.store m (word v 4+16) (word v 7)).trans
    (KeptBytes.store _ (word v 4-8) (0x4075e7:BitVec 64))
  have deep (w : Range) (hw : w ∈ [(word v 4+16,8),(word v 4-8,8)]) : Below c 48 w := by
    rcases List.mem_cons.mp hw with rfl|h
    · exact ⟨152,by decide,by change 48+8≤152; decide,a⟩
    · obtain rfl := List.mem_singleton.mp h
      exact ⟨176,by decide,by change 48+8≤176; decide,b⟩
  have aw := stack_within (i:=152) (n:=8) hp (by decide) (by decide)
  have bw := stack_within (i:=176) (n:=8) hp (by decide) (by decide)
  have wr {x n} (h : Within (x,n) (scratchBase c,stackScratch)) : Writable image.code m x n :=
    hp.code ▸ initial.writable (hp.stack.2.2.sub h.1 h.2)
  have wp : Writable image.code m (word v 4-8) 8 := wr (b ▸ bw)
  have cls := (input.chosen.fits input.small).1
  have table (j : Nat) (h : j<48) : sizeClassesAddr+(BitVec.ofNat 64 j <<< 1) =
      sizeClassesAddr+BitVec.ofNat 64 (2*j) :=
    (by decide : ∀ j, j<48 → sizeClassesAddr+(BitVec.ofNat 64 j <<< 1)=sizeClassesAddr+BitVec.ofNat 64 (2*j)) j h
  refine ⟨wr (a ▸ aw),wp,?_,?_⟩
  · rw [regs.class14,table _ cls]; exact (class_load heap.2.1 _ cls).1
  intro u uregs ctx
  let z := metaCallMem v m
  have kept : KeptBytes (saved c.call) z _ := body.trans push
  have all := prologue.trans kept
  have valid : HeapInv c.E z H := ⟨heap.1,heap.2.1.frame (hp.inj.of_space initial.space) push (by
    intro w hw
    have sub := (deep w hw).sub hp
    exact ⟨Nat.le_trans sub.2 hp.stack.2.1.1,scratch_fields hp heap.1 regions sub⟩),heap.2.2.of_kept push⟩
  have memory := slot_memory hp valid regions allocs base kept (by
    intro w hw; rcases List.mem_append.mp hw with h|h
    · exact writes w h
    · exact .inl (deep w h))
  refine ⟨?_,memory⟩
  have rsp : ctx.call.rsp=c.call.rsp-176 := uregs.rsp.trans b
  have bot : amScratchBase ctx=c.call.rsp-432 := by unfold amScratchBase; rw [rsp,BitVec.sub_sub]; rfl
  have sub (n : Nat) (le : n≤432) : Within (amScratchBase ctx,n) (scratchBase c,stackScratch) := by
    rw [bot]; exact stack_within hp le (by decide)
  have same (w : Range) : Within w w := ⟨Nat.le_refl _,Nat.le_refl _⟩
  have sub264 := sub (amDepth+8) (by decide)
  have ext : Within (amScratchBase ctx,amDepth+8) (scratchBase c,stackScratch+8) :=
    ⟨sub264.1,Nat.le_trans sub264.2 (Nat.add_le_add_left (Nat.le_add_right _ _) _)⟩
  obtain ⟨f,hf,_,_,_,_,dir,ctl⟩ := input.source
  have fs : word u 53=c.tp := (congrArg (Value.get 64) (uregs.kept 53 (by decide) (by decide) (by decide) (by decide))).trans
    ((congrArg Prod.fst (regs.controls.trans (ctl.trans hf.ctl))).trans hp.fs)
  have df : u[22].get 1=0 := (congrArg (Value.get 1) ((uregs.kept 22 (by decide) (by decide) (by decide) (by decide)).trans
    (regs.df.trans (dir.trans hf.df)))).trans hp.df
  refine ⟨⟨rfl,rfl⟩,⟨?_,?_⟩,memory.inj,valid,memory.errno,fs,hp.code,df,memory.sys,?_,⟨?_,?_,?_⟩,?_,?_⟩
  · rw [rsp]; exact all.readable (hp.stack.2.1.sub bw.1 bw.2)
  · change (memLoad (metaCallMem v m) (word u 4) 64).toNat<Memory.userLimit
    rw [uregs.rsp,metaCallMem,memLoad_memStore_kernel image.code _ _ (by decide) (by decide) _ (wp.memStore _ _)]
    decide
  · intro first
    have win : Window c.call.mem c.call.rsp stackScratch 0 :=
      ⟨hp.stack.1,Nat.le_trans (by omega) hp.ret.1.1,hp.stack.2.1,by rw [←ProvableZdr.Llama2c.image_code,←hp.code]; exact hp.stack.2.2,hp.inj⟩
    have ax := Calloc.auxv_sub ((hp.auxv (init ▸ first)).single List.mem_cons_self) (w':=(scratchBase c,stackScratch+0)) ⟨Nat.le_refl _,by simp⟩
    have view := ProvableZdr.Llama2c.Calls.HeapHere.auxv_kept win all (by
      intro w hw
      rcases List.mem_append.mp hw with h|h
      · obtain ⟨⟨j,x⟩,hj,rfl⟩ := List.mem_map.mp h
        have nz := spill_positive hj
        have nonzero : j.val≠0 := fun e => nz (Fin.ext e)
        have hi := j.isLt
        exact ⟨8*j.val,by unfold stackScratch; omega,by dsimp only; omega,rfl⟩
      · have off : Below c 48 w := (List.mem_append.mp h).elim (cold first w) (deep w)
        obtain ⟨k,hk,size,loc⟩ := off
        exact ⟨k,hk,by omega,loc⟩) ax
    exact Calloc.auxv_sub view sub264
  · have subRsp : (c.call.rsp-176).toNat=c.call.rsp.toNat-176 := ProvableZdr.Llama2c.rsp_sub_toNat (Nat.le_trans (by decide : 176≤stackScratch) hp.stack.1)
    rw [rsp,subRsp]; have h := hp.stack.1; unfold stackScratch at h; unfold amDepth; omega
  · exact all.readable (hp.stack.2.1.sub (sub amDepth (by decide)).1 (sub amDepth (by decide)).2)
  · exact all.writable (hp.stack.2.2.sub (sub amDepth (by decide)).1 (sub amDepth (by decide)).2)
  · intro w hw
    rw [show ctx.H.regions=c.H.regions from regions]
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl|rfl|rfl
    · exact hp.scratchApart (c.tp,8) (.head _)
    · exact hp.scratchApart (errnoAddr c.tp,4) (by simp [scratch])
    · have off := hp.scratchApart (scratchBase c,stackScratch) (by simp [scratch])
      exact ⟨NumDisjoint.within sub264 (same _) off.1,fun r hr => NumDisjoint.within (same _) sub264 (off.2.1 r hr),
        fun f hf => NumDisjoint.within (same _) sub264 (off.2.2 f hf)⟩
  · exact ⟨NumDisjoint.within (same _) ext hp.tlsApart.1,NumDisjoint.within (same _) ext hp.tlsApart.2⟩

end ProvableZdr.Mallocng.Malloc.Public
