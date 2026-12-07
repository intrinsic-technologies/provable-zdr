import ProvableZdr.Mallocng.Public.ParentMapPre

namespace ProvableZdr.Mallocng.Malloc.Public
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (Call Regs word Range NumDisjoint KeptBytes)
open ProvableZdr.Llama2c.StackWords (slot)
open ProvableZdr.Llama2c.Musl.Mman
open AllocSlot hiding blk

structure ParentMapEntry (c : HeapCall) (home : Nat) (d : Call) (H I : HeapState) (depth : Nat)
    (addr len : BitVec 64) (call : Call) : Prop where
  pre : MmapPre call call.args call.mem
  writes : wrapperWrites call=groupWritesAt c (entryOffset depth+96)
  mem : MemoryState c call.mem I
  frame : HeapFrameW c.H (ownWrites c 720) c.call.mem call.mem I
  caller : SlotCaller c call.mem I home
  upper : ParentStackWords c depth d.mem call.mem
  held : ParentHeld H I d.mem call.mem
  saves : SavedWords d call.mem
  length : memLoad call.mem (d.rsp-72) 64=len
  pair : memLoad call.mem (d.rsp-88) 128=pairOf addr
  links : memLoad call.mem addr 128=0

set_option maxRecDepth 8192 in
theorem parent_map_call {c home d H I sc n depth v m w z}
    (p : ParentInput c home d H sc n depth) (h : ParentIssued c home d H I sc n depth v m)
    (state : CounterState c.E I m z) (equal : mapCalleeRegs w=mapCalleeRegs v) (s : Frames) :
    ∃ u, (AllocSlot.blk 65 Fn.alloc_slot.b65 w z s).blockStep image=.ofOption
      (Thread.enterFn image "__mmap" u (mmapCallMem w z) (.call "alloc_slot" 66 (some ⟨64,0x407130⟩)::s)) ∧
      MmapCallRegs w u ∧ ParentMapEntry c home d H I depth (word v 5) (word w 10) ⟨u,mmapCallMem w z⟩ := by
  let off := entryOffset depth
  have hp := p.publicPre
  have cap : off+184≤stackScratch := by have := p.levels;unfold off entryOffset stackScratch;omega
  simp only [mapCalleeRegs,List.cons.injEq,and_true] at equal
  have sp : word w 4=word v 4 := congrArg (Value.get 64) equal.1
  have top : word w 4=c.call.rsp-BitVec.ofNat 64 (off+88) := by rw [sp,h.sp,p.sp,BitVec.sub_sub,BitVec.ofNat_add];rfl
  have len : word w 4+16=c.call.rsp-BitVec.ofNat 64 (off+72) := by rw [top];simp only [BitVec.ofNat_add];bv_omega
  have tag : word w 4-8=c.call.rsp-BitVec.ofNat 64 (off+96) := by rw [top];simp only [BitVec.ofNat_add];bv_omega
  have l := stack_within (i:=off+72) (n:=8) hp (by omega) (by omega)
  have r := stack_within (i:=off+96) (n:=8) hp (by omega) (by omega)
  have wr := state.kept.writable (len ▸ h.caller.write.sub l.1 l.2)
  have push := state.kept.writable (tag ▸ h.caller.write.sub r.1 r.2)
  obtain ⟨u,call,enter⟩ := b65_call_regs w z s wr push
  let inp : Call := ⟨u,mmapCallMem w z⟩
  have save := KeptBytes.store z (word w 4+16) (word w 10)
  have tagStore := KeptBytes.store (memStore z (word w 4+16) (word w 10)) (word w 4-8) (0x407130:BitVec 64)
  have put := save.trans tagStore
  have kb := state.kept.trans put
  have fits : off+96+amDepth≤720 := ScratchDepth.malloc_meta_scratch_le p.levels
  have physical {q : Range} (member : q∈[(word w 4+16,8),(word w 4-8,8)]) : ScratchDepth.SlotStackStore c off q := by
    rcases List.mem_cons.mp member with rfl|tail
    · exact ⟨off+72,by omega,by change off+8≤off+72;omega,len⟩
    · obtain rfl := List.mem_singleton.mp tail;exact ⟨off+96,by omega,by change off+8≤off+96;omega,tag⟩
  have footprint {q : Range} (member : q∈[(ctxAddr,ctxSize)]++[(word w 4+16,8),(word w 4-8,8)]) : ScratchDepth.SlotStore c I off q := by
    rcases List.mem_append.mp member with old|last
    · obtain rfl := List.mem_singleton.mp old;exact .inr (.inl ⟨Nat.le_refl _,Nat.le_refl _⟩)
    · exact .inl (physical last)
  have deep {q} (hw : q∈[(word w 4+16,8),(word w 4-8,8)]) := (physical hw).wide
  have sites {q} (hw : q∈[(ctxAddr,ctxSize)]++[(word w 4+16,8),(word w 4-8,8)]) : ParentWrite c I depth q := (footprint hw).wide
  have inv : HeapInv c.E inp.mem I := ⟨state.inv.1,state.inv.2.1.frame state.inj put (by
    intro q hq;have sub := (deep hq).sub hp
    exact ⟨Nat.le_trans sub.2 h.caller.read.1,inner_fields hp h.mem h.caller sub⟩),state.inv.2.2.of_kept put⟩
  obtain ⟨mem,caller⟩ := inner_store_frame hp h.mem h.caller kb (fun _ hq => ParentWrite.inner p.positive (sites hq)) inv rfl rfl rfl
  have loc {k : Nat} (le : k≤stackScratch) : (c.call.rsp-BitVec.ofNat 64 k).toNat=c.call.rsp.toNat-k :=
    ProvableZdr.Llama2c.rsp_sub_toNat (Nat.le_trans le hp.stack.1)
  have fs : word u 53=c.tp := ((congrArg (Value.get 64) (enter.kept 53 (by decide) (by decide))).trans
    (congrArg (Value.get 64) equal.2.2.2.2.2.2.2.2)).trans ((congrArg Prod.fst h.control).trans p.fs)
  have ret : inp.Returnable := by
    refine ⟨?_,?_⟩
    · change Readable inp.mem (word u 4) 8
      rw [enter.rsp,tag];exact caller.read.sub r.1 r.2
    · change (memLoad (mmapCallMem w z) (word u 4) 64).toNat<Memory.userLimit
      rw [enter.rsp,mmapCallMem,memLoad_memStore_kernel image.code _ _ (by decide) (by decide) _ (push.memStore _ _)]
      decide
  obtain ⟨pre,writes⟩ := parent_map_pre hp mem caller ret (enter.rsp.trans tag) (by omega) (by omega) fs enter.args
  have up : ParentStackWords c depth m inp.mem := parent_upper_kept hp h.mem h.caller (by change off≤stackScratch;omega) kb
    (fun _ hw => sites hw)
  have full {q t} (lim : q.toNat+t/8≤Memory.userLimit) (ctx : NumDisjoint (q,t/8) (ctxAddr,ctxSize))
      (apart : ∀ x∈[(word w 4+16,8),(word w 4-8,8)], NumDisjoint (q,t/8) x) :
      memLoad inp.mem q t=memLoad m q t := by
    apply kb.load_disj h.mem.inj lim
    intro v' member
    rcases List.mem_append.mp member with cxt|stk
    · obtain rfl := List.mem_singleton.mp cxt;exact ⟨h.mem.inv.2.1.ctxRW.1.1,ctx⟩
    · exact ⟨Nat.le_trans ((deep stk).sub hp).2 h.caller.read.1,apart _ stk⟩
  have live {addr : BitVec 64} (issued : I.Issued addr) (unused : addr∉I.metaAddrs++I.freeAddrs) :
      memLoad inp.mem addr 128=memLoad m addr 128 := by
    have keep := issued
    obtain ⟨A,ha,i,hi,e,_⟩ := issued
    obtain ⟨reg,hr,_,part,low⟩ := h.mem.inv.1.layout.slot_region (show AreaSlot I addr from ⟨A,ha,i,hi,e⟩)
    have sub := (show Within (addr,16) (addr,metaBytes) from ⟨Nat.le_refl _,by dsimp [metaBytes];omega⟩).trans part
    apply full (Nat.le_trans sub.2 low) (AmRange.apartCtx h.mem.inv.1 (.held keep unused ⟨Nat.le_refl _,by dsimp [metaBytes];omega⟩))
    intro q hq;have inner := (deep hq).sub hp
    exact NumDisjoint.within sub (show Within q (scratchBase c,stackScratch+8) from ⟨inner.1,Nat.le_trans inner.2 (by dsimp only;omega)⟩)
      (h.caller.stackRegions reg hr)
  have staged {k t : Nat} (high : k≤off+88) (width : t/8≤k) (avoid : k≤off+64 ∨ off+72+t/8≤k) :
      memLoad inp.mem (c.call.rsp-BitVec.ofNat 64 k) t=memLoad m (c.call.rsp-BitVec.ofNat 64 k) t := by
    have part := stack_within (i:=k) (n:=t/8) hp width (by omega)
    apply full (Nat.le_trans part.2 h.caller.read.1) (NumDisjoint.within part ⟨Nat.le_refl _,Nat.le_refl _⟩
      (hp.scratchApart _ (by simp [scratch])).1)
    intro q hq;rcases List.mem_cons.mp hq with rfl|tail
    · rw [len];unfold NumDisjoint;dsimp only;rw [loc (by omega),loc (by omega)];have := hp.stack.1;omega
    · obtain rfl := List.mem_singleton.mp tail;rw [tag];right;dsimp only
      rw [loc (by omega),loc (by omega)];have := hp.stack.1;omega
  have saved : SavedWords d inp.mem := ⟨fun i => kb.readable (h.saves.rd i),fun i => by
    apply Eq.trans _ (h.saves.val i)
    rw [slot,p.sp,BitVec.sub_sub,←BitVec.ofNat_add]
    exact staged (by have := i.isLt;change off+8*i.val≤off+88;omega) (by unfold entryOffset;omega)
      (.inl (by have := i.isLt;change off+8*i.val≤off+64;omega))⟩
  have length : memLoad inp.mem (word w 4+16) 64=word w 10 := by
    apply Eq.trans (tagStore.load_disj (a:=word w 4+16) (n:=64) (state.inj.of_space save.space) wr.1 ?_)
      (memLoad_memStore_kernel image.code z _ (by decide) (by decide) _ wr)
    intro q hq;obtain rfl := List.mem_singleton.mp hq
    exact ⟨push.1,.inr (by dsimp only;rw [tag,len,loc (by omega),loc (by omega)];have := hp.stack.1;omega)⟩
  refine ⟨u,call,enter,pre,writes,mem,ScratchDepth.slot_stores_frame hp h.mem h.caller h.frame kb (fun _ hw => footprint hw) rfl,caller,fun hk hn => (up hk hn).trans (h.upper hk hn),?_,saved,?_,?_,
    (live h.issued h.unlisted).trans h.zero⟩
  · intro addr hi hu;obtain ⟨ih,uh,eq⟩ := h.held addr hi hu;exact ⟨ih,uh,(live ih uh).trans eq⟩
  · have eq : d.rsp-72=word w 4+16 := by rw [sp,h.sp];bv_omega
    rw [eq];exact length
  · apply Eq.trans _ (h.sp ▸ h.pair)
    have pairAt : d.rsp-88=c.call.rsp-BitVec.ofNat 64 (off+88) := by rw [p.sp,BitVec.sub_sub,BitVec.ofNat_add];rfl
    rw [pairAt];exact staged (Nat.le_refl _) (by omega) (.inr (by omega))

end ProvableZdr.Mallocng.Malloc.Public
