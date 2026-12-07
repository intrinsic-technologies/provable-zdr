import ProvableZdr.Mallocng.Public.Slot

namespace ProvableZdr.Mallocng.Malloc.Public
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (Regs word Call KeptBytes savedControls)
open ProvableZdr.Llama2c.StackWords (save_kept)
open AllocSlot (saved spills)

theorem slot_push : SlotPush := by
  intro c sc v hp small chosen regs s
  let m := saved c.call
  let mid := memStore m (word v 4+12) ((word v 2).setWidth 32)
  have loc1 : word v 4+12 = c.call.rsp-60 := by rw [regs.sp]; bv_omega
  have loc2 : word v 4-8 = c.call.rsp-80 := by rw [regs.sp]; bv_omega
  have in1 : Within (word v 4+12,4) (scratchBase c,stackScratch) := loc1 ▸ stack_within hp (by decide) (by decide)
  have in2 : Within (word v 4-8,8) (scratchBase c,stackScratch) := loc2 ▸ stack_within hp (by decide) (by decide)
  have saves := save_kept c.call (spills c.call) c.call.mem
  have after := (KeptBytes.store m (word v 4+12) ((word v 2).setWidth 32)).trans (KeptBytes.store mid (word v 4-8) slotPC)
  have all := saves.trans after
  have w1 := saves.writable (hp.stack.2.2.sub in1.1 in1.2)
  have w2 := (saves.writable (hp.stack.2.2.sub in2.1 in2.2)).memStore (word v 4+12) ((word v 2).setWidth 32)
  rw [hp.code] at w1 w2
  have mi := saved_inv hp
  have inj := hp.inj.of_space saves.space
  have inv : HeapInv c.E (slotMem c v) c.H := ⟨mi.1,mi.2.1.frame inj after (by
    intro x hx
    have inside : Within x (scratchBase c,stackScratch) := by
      rcases List.mem_append.mp hx with h | h
      · obtain rfl := List.mem_singleton.mp h; exact in1
      · obtain rfl := List.mem_singleton.mp h; exact in2
    exact ⟨Nat.le_trans inside.2 hp.stack.2.1.1,scratch_fields hp mi.1 rfl inside⟩),mi.2.2.of_kept after⟩
  have pc : place___libc_malloc_impl.pc Fn.__libc_malloc_impl.code 88=slotPC := by decide +kernel
  have call : ∃ u, (blk 18 Fn.__libc_malloc_impl.b18 v m s).blockStep image =
      .ofOption (Thread.enterFn image "alloc_slot" u (slotMem c v) (slotFrames s)) ∧
      word u 4=word v 4-8 ∧ word u 7=((word v 2).setWidth 32).setWidth 64 ∧
      word u 6=word v 5 ∧ u[5]=v[5] ∧ u[13]=v[13] ∧ u[14]=v[14] ∧ u[22]=v[22] ∧ savedControls u=savedControls v := by
    rw [Thread.blockStep_enter func_malloc,Fn.__libc_malloc_impl.b18_eval]
    simp only [word] at w1 w2
    erw [ite_eq_left w1,ite_eq_left w2]; rw [pc]
    refine ⟨?_,?jump,?_,?_,?_,?_,?_,?_,?_,?_⟩
    case jump => rfl
    all_goals rfl
  obtain ⟨u,call,sp,arg,size,bp,ctx,lock,df,ctl⟩ := call
  let d : Call := ⟨u,slotMem c v⟩
  have ret : d.ret=slotPC := by
    change memLoad (slotMem c v) (word u 4) 64=_
    rw [sp,slotMem,memLoad_memStore_kernel image.code _ _ (by decide) (by decide) _ w2]
  have room : d.Returnable := ⟨by
    change Readable (slotMem c v) (word u 4) 8
    rw [sp]; exact all.readable (hp.stack.2.1.sub in2.1 in2.2),by rw [ret]; decide⟩
  have bound := (chosen.fits small).1
  have scWord : ((BitVec.ofNat 64 sc).setWidth 32).setWidth 64 = BitVec.ofNat 64 sc := by
    exact (show ∀ k, k<48 → ((BitVec.ofNat 64 k).setWidth 32).setWidth 64=BitVec.ofNat 64 k by decide) sc bound
  have enter : Thread.enterFn image "alloc_slot" u (slotMem c v) (slotFrames s) =
      some (AllocSlot.blk 0 Fn.alloc_slot.b0 d.args d.mem (slotFrames s)) := by
    rw [Thread.enterFn_of_func AllocSlot.func_alloc_slot];rfl
  rw [enter] at call
  have rsp : d.rsp=c.call.rsp-80 := sp.trans loc2
  exact ⟨d,⟨small,chosen,⟨v,regs,rfl,bp,ctx,lock,df,ctl⟩,arg.trans (regs.classArg ▸ scWord),
    size.trans regs.req,rsp,ret,room,AllocSlot.SlotStack.of_heapPre hp hp.code d 0 (by decide) rsp all.space,
    inv,hp.inj.of_space all.space⟩,call⟩

end ProvableZdr.Mallocng.Malloc.Public
