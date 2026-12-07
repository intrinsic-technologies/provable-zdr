import ProvableZdr.Mallocng.Public.MapWrapper
import ProvableZdr.Mallocng.Public.MetaResult

namespace ProvableZdr.Mallocng.Malloc.Public
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (Call Regs Range word NumDisjoint KeptBytes)
open ProvableZdr.Llama2c.StackWords (slot)
open AllocSlot hiding blk

structure MapMemory (c : HeapCall) (sc : Nat) (d : Call) (H : HeapState) (addr : BitVec 64) (m : KernelData) : Prop where
  mem : MemoryState c m H
  frame : HeapFrameW c.H (ownWrites c 720) c.call.mem m H
  caller : SlotCaller c m H sc
  saves : SavedWords d m
  pair : memLoad m (c.call.rsp-168) 128=pairOf addr
  links : memLoad m addr 128=0

theorem group_entry_memory {c sc d v m H w z u} (hp : HeapPre c c.call.args c.call.mem)
    (h : Issued c sc d v m H) (state : CounterState c.E H m z)
    (regs : mapCalleeRegs w=mapCalleeRegs v) (enter : MmapCallRegs w u) :
    let inp : Call := ⟨u,mmapCallMem w z⟩
    let addr := word v 5
    MapMemory c sc d H addr inp.mem ∧ wrapperWrites inp=[(c.call.rsp-240,64),(errnoAddr c.tp,4)] := by
  intro inp addr
  simp only [mapCalleeRegs,List.cons.injEq,and_true] at regs
  have sp : word w 4=word v 4 := congrArg (Value.get 64) regs.1
  have orig : word v 4=c.call.rsp-168 := by rw [h.sp,h.input.rsp,BitVec.sub_sub];rfl
  have top := sp.trans orig
  have len : word w 4+16=c.call.rsp-152 := by rw [top];bv_omega
  have tag : word w 4-8=c.call.rsp-176 := by rw [top,BitVec.sub_sub];rfl
  have support (q : Range) (hw : q ∈ [(word w 4+16,8),(word w 4-8,8)]) : Below c 128 q := by
    rcases List.mem_cons.mp hw with rfl|tail
    · exact ⟨152,by decide,by change 128+8≤152;decide,len⟩
    · obtain rfl := List.mem_singleton.mp tail; exact ⟨176,by decide,by change 128+8≤176;decide,tag⟩
  have put := (KeptBytes.store z (word w 4+16) (word w 10)).trans
    (KeptBytes.store _ (word w 4-8) (0x407130:BitVec 64))
  have kb := state.kept.trans put
  have same (x : Range) : Within x x := ⟨Nat.le_refl _,Nat.le_refl _⟩
  have inv : HeapInv c.E inp.mem H := ⟨state.inv.1,state.inv.2.1.frame state.inj put (by
    intro x hx; have sub := (support x hx).sub hp
    exact ⟨Nat.le_trans sub.2 h.caller.read.1,inner_fields hp h.memory h.caller sub⟩),state.inv.2.2.of_kept put⟩
  obtain ⟨mem,caller⟩ := inner_store_frame hp h.memory h.caller kb (by
    intro x hx;rcases List.mem_append.mp hx with ctx|stk
    · obtain rfl := List.mem_singleton.mp ctx; exact .inr (.inl (same _))
    · exact .inl (support x stk)) inv rfl rfl rfl
  have narrow := ScratchDepth.pre_at_depth hp (by decide : 720≤stackScratch)
  have wide := ScratchDepth.same_stack_within hp.stack.1 (by decide : 720≤stackScratch) 0
  have tight : HeapFrameW c.H (ownWrites c 720) c.call.mem inp.mem H := by
    apply ScratchDepth.bounded_stores h.frame kb h.memory.inj h.memory.sys h.memory.inv
      (hp.code ▸ h.caller.write.sub wide.1 wide.2) rfl
    intro q hq
    rcases List.mem_append.mp hq with ctx | localStore
    · obtain rfl := List.mem_singleton.mp ctx; exact .inr (.inl (same _))
    · rcases List.mem_append.mp localStore with a | b
      · obtain rfl := List.mem_singleton.mp a
        exact .inl (len ▸ stack_within (i:=152) narrow (by decide) (by decide))
      · obtain rfl := List.mem_singleton.mp b
        exact .inl (tag ▸ stack_within (i:=176) narrow (by decide) (by decide))
  have keep {a : BitVec 64} {n : Nat} (low : a.toNat+n/8≤Memory.userLimit) (ctx : NumDisjoint (a,n/8) (ctxAddr,ctxSize))
      (left : NumDisjoint (a,n/8) (c.call.rsp-152,8)) (right : NumDisjoint (a,n/8) (c.call.rsp-176,8)) :
      memLoad inp.mem a n=memLoad m a n := by
    apply kb.load_disj h.memory.inj low
    intro q hq
    rcases List.mem_append.mp hq with ctx'|stk
    · obtain rfl := List.mem_singleton.mp ctx';exact ⟨h.memory.inv.2.1.ctxRW.1.1,ctx⟩
    · have bound := Nat.le_trans ((support q stk).sub hp).2 h.caller.read.1
      rcases List.mem_cons.mp stk with rfl|tail
      · exact ⟨bound,len ▸ left⟩
      · obtain rfl := List.mem_singleton.mp tail;exact ⟨bound,tag ▸ right⟩
  have depth := hp.stack.1
  have pos {k : Nat} (hk : k≤stackScratch) : (c.call.rsp-BitVec.ofNat 64 k).toNat=c.call.rsp.toNat-k :=
    ProvableZdr.Llama2c.rsp_sub_toNat (Nat.le_trans hk depth)
  have p152 : (c.call.rsp-152).toNat=c.call.rsp.toNat-152 := pos (k:=152) (by decide)
  have p176 : (c.call.rsp-176).toNat=c.call.rsp.toNat-176 := pos (k:=176) (by decide)
  have src (k n : Nat) (lo : n/8≤k) (hi : k≤168) (apart1 : k≤144 ∨ 152+n/8≤k) :
      memLoad inp.mem (c.call.rsp-BitVec.ofNat 64 k) n=memLoad m (c.call.rsp-BitVec.ofNat 64 k) n := by
    have sub := stack_within hp lo (Nat.le_trans hi (by decide : 168≤stackScratch))
    have pk := pos (Nat.le_trans hi (by decide))
    apply keep (Nat.le_trans sub.2 h.caller.read.1) (NumDisjoint.within sub (same _) (hp.scratchApart _ (by simp [scratch])).1)
    all_goals unfold NumDisjoint;dsimp only; first | rw [pk,p152] | rw [pk,p176]
    all_goals unfold stackScratch at depth;omega
  have inner : SavedWords d inp.mem := ⟨fun j => kb.readable (h.innerSaves.rd j),fun j => by
    apply Eq.trans _ (h.innerSaves.val j);rw [inner_slot_addr h.input]
    exact src _ 64 (by omega) (by have := j.isLt;omega) (.inl (by have := j.isLt;omega))⟩
  obtain ⟨A,hA,j,hj,e,_⟩ := h.issued
  have slotA : AreaSlot H addr := ⟨A,hA,j,hj,e⟩
  obtain ⟨r,hr,_,area,low⟩ := h.memory.inv.1.layout.slot_region slotA
  have links : Within (addr,16) (addr,metaBytes) := ⟨Nat.le_refl _,Nat.add_le_add_left (by decide : 16≤metaBytes) _⟩
  have sep {k : Nat} (hi : k≤stackScratch) (lo : 8≤k) :=
    NumDisjoint.within (links.trans area) ((stack_within hp lo hi).trans (show Within (scratchBase c,stackScratch) (scratchBase c,stackScratch+8) from
      ⟨Nat.le_refl _,by dsimp;omega⟩)) (h.caller.stackRegions r hr)
  have fs : word u 53=c.tp := by
    obtain ⟨f,hf,_,_,_,_,_,ctl⟩ := h.input.source
    exact ((congrArg (Value.get 64) (enter.kept 53 (by decide) (by decide))).trans
      (congrArg (Value.get 64) regs.2.2.2.2.2.2.2.2)).trans ((congrArg Prod.fst (h.control.trans (ctl.trans hf.ctl))).trans hp.fs)
  have frame : Musl.wrapperFrame u ProvableZdr.Llama2c.Musl.Mman.mmapDepth=(c.call.rsp-240,64) := by
    refine Prod.ext ?_ rfl;change word u 4-64=_
    rw [enter.rsp,tag,BitVec.sub_sub];rfl
  refine ⟨⟨mem,tight,caller,inner,(src 168 128 (by decide) (by decide) (.inr (by decide))).trans (orig ▸ h.pair),
    (keep (Nat.le_trans (links.trans area).2 low) (NumDisjoint.within links (same _) (h.memory.inv.1.layout.slot_ctx slotA))
      (sep (k:=152) (by decide) (by decide)) (sep (k:=176) (by decide) (by decide))).trans h.nullLinks⟩,?_⟩
  change [Musl.wrapperFrame u ProvableZdr.Llama2c.Musl.Mman.mmapDepth,(Musl.errnoSlotOf u inp.mem,4)]=_
  rw [frame,show Musl.errnoSlotOf u inp.mem=errnoAddr c.tp from Free.slot_at mem.errno fs]

end ProvableZdr.Mallocng.Malloc.Public
