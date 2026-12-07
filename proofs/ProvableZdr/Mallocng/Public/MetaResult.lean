import ProvableZdr.Mallocng.Public.Fresh
import ProvableZdr.Mallocng.Public.SlotStoreFrame
import ProvableZdr.Mallocng.ScratchDepth.SlotMetaFrame

namespace ProvableZdr.Mallocng.Malloc.Public
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (Call Regs word Range NumDisjoint KeptBytes savedControls)
open ProvableZdr.Llama2c.StackWords (slot)
open AllocSlot hiding blk

structure MetaResult (c : HeapCall) (sc : Nat) (d : Call) (v : Regs) (m : KernelData) (J : HeapState) : Prop where
  pages : J.dataPages ≤ c.H.dataPages+2
  init : J.ctx.initDone=1
  vacancies : Budget.vacancies J=Budget.vacancies c.H
  input : SlotInput c sc d
  mem : MemoryState c m J
  frame : HeapFrameW c.H (ownWrites c 720) c.call.mem m J
  caller : SlotCaller c m J sc
  saves : SavedWords d m
  sp : word v 4=c.call.rsp-168
  units : word v 13=BitVec.ofNat 64 (sizeClass sc)
  class12 : word v 12=BitVec.ofNat 64 sc
  class14 : word v 14=BitVec.ofNat 64 sc
  context : word v 15=ctxAddr
  control : savedControls v=savedControls d.args
  df : v[22].get 1=0
  req : memLoad m (c.call.rsp-152) 64=word c.call.args 7
  empty : J.rings sc=[]
  issued : word v 0≠0 → AreaSlot J (word v 0) ∧ J.Issued (word v 0) ∧ word v 0 ∉ J.metaAddrs++J.freeAddrs
  zero : word v 0≠0 → memLoad m (word v 0) 128=0

theorem meta_result {c s rs v m} (hp : HeapPre c c.call.args c.call.mem)
    (site : Meta132 c s rs (AllocSlot.blk 132 Fn.alloc_slot.b132 v m (slotFrames s))) :
    (∀ r∈rs, SiteReply c.E c.call.mem.current r) ∧ ∃ sc d J, MetaResult c sc d v m J := by
  cases site with
  | @mk before after t ctx u z o start call context pre post reps =>
    obtain ⟨⟨callEq,env,tp,keep,mem⟩,sc,d,old,b,input,needs,regs,empty,_,_,entry,heap,prior⟩ := context
    obtain ⟨_,df,J,am,frame⟩ := post
    have arg : ctx.call.args=u := congrArg Call.args callEq
    have store : ctx.call.mem=z := congrArg Call.mem callEq
    have rsp : ctx.call.rsp=c.call.rsp-176 := (congrArg Call.rsp callEq).trans prior.sp
    have regions : ctx.H.regions=c.H.regions := by rw [heap]; cases old <;> rfl
    have before : HeapFrameW c.H (ownWrites c 720) c.call.mem ctx.call.mem ctx.H := by
      rw [store,entry,heap]; exact ScratchDepth.slot_meta_entry_frame hp input needs regs
    have tight := ScratchDepth.meta_return_frame (offset:=176) before am tp rsp
      (Nat.le_trans (by decide : 720≤stackScratch) hp.stack.1) (by decide)
    have h := meta_return_view hp env tp keep rsp regions (store ▸ mem) (store ▸ prior.caller) am frame
    obtain ⟨_,sp,_,_,cx,u13,u14,u15,control⟩ := am.returns
    rw [arg] at cx u13 u14 u15 control
    have saves : SavedWords d o.store := by
      have sub (i : Fin 7) : Within (slot d i,8) (scratchBase c,stackScratch) := by
        rw [inner_slot_addr input]
        exact stack_within hp (by omega) (by have := i.isLt; unfold stackScratch; omega)
      refine ⟨fun i => h.caller.read.sub (sub i).1 (sub i).2,?_⟩
      intro i
      apply Eq.trans _ (prior.saves.val i)
      rw [inner_slot_addr input,←store]
      exact h.load (by have := i.isLt; omega) (by omega)
    have retsp : word o.values 4=c.call.rsp-168 := by rw [sp,rsp]; bv_omega
    have pages : J.dataPages ≤ c.H.dataPages+2 := by
      have grow := am.dataPages
      rw [heap] at grow
      cases old <;> exact grow
    have vacancies : Budget.vacancies J = Budget.vacancies c.H := by
      have eq := Budget.metadata_vacancies am
      rw [eq,heap]
      cases old with
      | none => rfl
      | some g => exact Budget.dequeue_vacancies c.H g
    exact ⟨reps,sc,d,J,pages,am.rel.init,vacancies,input,h.memory,tight,h.caller,saves,retsp,u13.trans prior.units,cx.trans prior.class12,
      u14.trans prior.class14,u15.trans prior.context,control.trans prior.control,df,
      (h.load (k:=152) (n:=64) (by decide) (by decide)).trans (store ▸ prior.req),
      (congrFun am.rel.rings sc).trans (heap ▸ empty),am.rel.fresh,am.zero⟩

set_option maxRecDepth 8192 in
theorem result_stack {c sc d v m H} (hp : HeapPre c c.call.args c.call.mem) (h : MetaResult c sc d v m H) :
    SlotStack d H ∧ RecursiveSite H m (word v 4) := by
  have same (a : Range) : Within a a := ⟨Nat.le_refl _,Nat.le_refl _⟩
  have ext {w : Range} (x : Within w (scratchBase c,stackScratch)) :
      Within w (scratchBase c,stackScratch+8) := ⟨x.1,by have := x.2; dsimp only at *; omega⟩
  have win : word v 4-96=c.call.rsp-264 := by rw [h.sp,BitVec.sub_sub]; rfl
  have sub : Within (recursiveWindow (word v 4)) (scratchBase c,stackScratch) := by
    unfold recursiveWindow; rw [win]; exact stack_within hp (by decide) (by decide)
  have stack := h.input.stack
  have apart := hp.scratchApart (scratchBase c,stackScratch) (by simp [scratch])
  have depth := hp.stack.1
  have pos : (word v 4).toNat=c.call.rsp.toNat-168 := h.sp ▸ ProvableZdr.Llama2c.rsp_sub_toNat (Nat.le_trans (by decide : 168≤stackScratch) depth)
  have align := hp.rspAlign
  refine ⟨{stack with regions := ?_},⟨by rw [pos]; unfold stackScratch at depth; omega,
    by rw [pos]; unfold stackScratch at depth; omega,h.caller.read.sub sub.1 sub.2,h.caller.write.sub sub.1 sub.2,
    NumDisjoint.within (same _) sub apart.1.symm,fun r hr => NumDisjoint.within (same _) (ext sub) (h.caller.stackRegions r hr),
    fun f hf => NumDisjoint.within (same _) sub (apart.2.2 f hf)⟩⟩
  intro r hr i; rw [inner_slot_addr h.input]
  exact NumDisjoint.within (same _) (ext (stack_within hp (by omega) (by have := i.isLt; unfold stackScratch; omega))) (h.caller.stackRegions r hr)

/-- The two pointer copies fit between the saved request and the nested return address. -/
theorem pair_frame {c sc d v m H} (hp : HeapPre c c.call.args c.call.mem) (h : MetaResult c sc d v m H)
    (p : BitVec 128) :
    let a := word v 4
    let z := memStore m a p
    MemoryState c z H ∧ SlotCaller c z H sc ∧ SavedWords d z ∧
      memLoad z (c.call.rsp-152) 64=word c.call.args 7 := by
  intro a z
  have kb := KeptBytes.store m a p
  have sub : Within (a,16) (scratchBase c,stackScratch) := by
    dsimp only [a]; rw [h.sp]; exact stack_within hp (by decide) (by decide)
  have fields := inner_fields hp h.mem h.caller sub
  have wr : Writable image.code m a 16 := h.caller.write.sub sub.1 sub.2
  have inv : HeapInv c.E z H := ⟨h.mem.inv.1,h.mem.inv.2.1.frame h.mem.inj kb
    (by intro w hw; obtain rfl := List.mem_singleton.mp hw; exact ⟨wr.1,fields⟩),h.mem.inv.2.2.of_kept kb⟩
  obtain ⟨mem,caller⟩ := inner_store_frame hp h.mem h.caller kb (by
    intro w hw; obtain rfl := List.mem_singleton.mp hw
    exact .inl ⟨168,by decide,by change 128+16≤168; decide,h.sp⟩) inv rfl rfl rfl
  have depth := hp.stack.1
  have addr {k : Nat} (hk : k≤stackScratch) : (c.call.rsp-BitVec.ofNat 64 k).toNat=c.call.rsp.toNat-k :=
    ProvableZdr.Llama2c.rsp_sub_toNat (Nat.le_trans hk depth)
  have pos : a.toNat=c.call.rsp.toNat-168 := by dsimp only [a]; rw [h.sp]; exact addr (k:=168) (by decide)
  have read := stack_within (i:=152) (n:=8) hp (by decide) (by decide)
  have req := kb.load_disj (a:=c.call.rsp-152) (n:=64) h.mem.inj (Nat.le_trans read.2 h.caller.read.1) (by
    intro w hw; obtain rfl := List.mem_singleton.mp hw
    refine ⟨wr.1,Or.inr ?_⟩
    change a.toNat+16≤(c.call.rsp-152).toNat
    have lo : (c.call.rsp-152).toNat=c.call.rsp.toNat-152 := addr (k:=152) (by decide)
    rw [pos,lo]; unfold stackScratch at depth; omega)
  refine ⟨mem,caller,h.saves.kept kb ?_,req.trans h.req⟩
  intro i w hw; obtain rfl := List.mem_singleton.mp hw
  apply h.mem.inj.apart (h.saves.rd i).1 wr.1
  right; change a.toNat+16≤(slot d i).toNat
  rw [inner_slot_addr h.input,addr (by have := i.isLt; unfold stackScratch; omega),pos]
  have := i.isLt; unfold stackScratch at depth; omega

end ProvableZdr.Mallocng.Malloc.Public
