import ProvableZdr.Mallocng.Public.ParentPrologue

namespace ProvableZdr.Mallocng.Malloc.Public
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (Call Regs word Range NumDisjoint KeptBytes savedControls)
open ProvableZdr.Llama2c.StackWords (slot)
open AllocSlot hiding blk
open Prelude.Execution.CallingConvention (mxcsrControlBits)

structure ParentMetaEntry (c : HeapCall) (home : Nat) (d : Call) (H I : HeapState)
    (sc n depth : Nat) (u : Regs) (z : KernelData) : Prop where
  pre : AmPre (parentMetaContext c I u z) u z
  mem : MemoryState c z I
  frame : HeapFrameW c.H (ownWrites c 720) c.call.mem z I
  caller : SlotCaller c z I home
  upper : ParentStackWords c depth d.mem z
  held : ParentHeld H I d.mem z
  saves : SavedWords d z
  req : memLoad z (d.rsp-72) 64=BitVec.ofNat 64 n
  sp : word u 4=c.call.rsp-BitVec.ofNat 64 (entryOffset depth+96)
  units : word u 13=BitVec.ofNat 64 (sizeClass sc)
  class12 : word u 12=BitVec.ofNat 64 sc
  class14 : word u 14=BitVec.ofNat 64 sc
  context : word u 15=ctxAddr
  control : savedControls u=savedControls d.args

set_option maxRecDepth 8192 in
theorem parent_meta_call {c home d H sc n depth old v} (p : ParentInput c home d H sc n depth)
    (prior : ParentPrologue c home d H sc depth old) (regs : DequeuedRegs d sc v)
    (saves : SavedWords d (freshMem d old)) (s : Frames) :
    let m := freshMem d old
    ∃ u, (AllocSlot.blk 131 Fn.alloc_slot.b131 v m s).blockStep image =
      .ofOption (Thread.enterFn image "__malloc_alloc_meta" u (metaCallMem v m) (.call "alloc_slot" 132 (some ⟨64,0x4075e7⟩)::s)) ∧
      ParentMetaEntry c home d H (freshHeap H old) sc n depth u (metaCallMem v m) := by
  intro m
  let off := entryOffset depth
  let I := freshHeap H old
  have hp := p.publicPre
  have mem := prior.memory
  have caller := prior.caller
  have inj := mem.inj
  have levels := p.levels
  have cap : off+96+amDepth≤stackScratch := by unfold off entryOffset amDepth stackScratch;omega
  have top : word v 4=c.call.rsp-BitVec.ofNat 64 (off+88) := by rw [regs.stack,p.sp,BitVec.sub_sub,BitVec.ofNat_add];rfl
  have a : word v 4+16=c.call.rsp-BitVec.ofNat 64 (off+72) := by rw [top];simp only [BitVec.ofNat_add];bv_omega
  have b : word v 4-8=c.call.rsp-BitVec.ofNat 64 (off+96) := by rw [top];simp only [BitVec.ofNat_add];bv_omega
  have aa := stack_within (i:=off+72) (n:=8) hp (by omega) (by omega)
  have bb := stack_within (i:=off+96) (n:=8) hp (by omega) (by omega)
  have wa : Writable image.code m (word v 4+16) 8 := a ▸ caller.write.sub aa.1 aa.2
  have wb : Writable image.code m (word v 4-8) 8 := b ▸ caller.write.sub bb.1 bb.2
  have bound := (p.classOf.fits p.small).1
  have table : sizeClassesAddr+(word v 14 <<< 1)=sizeClassesAddr+BitVec.ofNat 64 (2*sc) := by
    rw [regs.class14];exact (by decide : ∀ j, j<48 → sizeClassesAddr+(BitVec.ofNat 64 j <<< 1) =
      sizeClassesAddr+BitVec.ofNat 64 (2*j)) sc bound
  obtain ⟨u,call,ur⟩ := b131_call v m s wa wb (table ▸ (class_load mem.inv.2.1 sc bound).1)
  let z := metaCallMem v m
  have save := KeptBytes.store m (word v 4+16) (word v 7)
  have push := KeptBytes.store (saveRequest v m) (word v 4-8) (0x4075e7:BitVec 64)
  have put := save.trans push
  have fits : off+96+amDepth≤720 := ScratchDepth.malloc_meta_scratch_le p.levels
  have physical (w : Range) (hw : w∈[(word v 4+16,8),(word v 4-8,8)]) : ScratchDepth.SlotStackStore c (off+48) w := by
    rcases List.mem_cons.mp hw with rfl|rest
    · exact ⟨off+72,by omega,by dsimp only;omega,a⟩
    · obtain rfl := List.mem_singleton.mp rest;exact ⟨off+96,by omega,by dsimp only;omega,b⟩
  have deep w hw := (physical w hw).wide
  have within (w : Range) (hw : w∈[(word v 4+16,8),(word v 4-8,8)]) := (deep w hw).sub hp
  have below (w : Range) (hw : w∈[(word v 4+16,8),(word v 4-8,8)]) : ParentWrite c I depth w := by
    obtain ⟨k,cap,dist,loc⟩ := deep w hw
    exact .inl ⟨k,cap,by change off+w.2≤k;omega,loc⟩
  have valid : HeapInv c.E z I := ⟨mem.inv.1,mem.inv.2.1.frame inj put (by
    intro w hw;exact ⟨Nat.le_trans (within w hw).2 caller.read.1,inner_fields hp mem caller (within w hw)⟩),
    mem.inv.2.2.of_kept put⟩
  obtain ⟨after,caller'⟩ := inner_store_frame hp mem caller put (fun w hw => ParentWrite.inner p.positive (below w hw)) valid rfl rfl rfl
  have room : DataRoom z I 2 := ParentPrefix.room p.ancestors hp p.grouped (by cases old <;> rfl)
    after.frame.kernel.currentProcess after.base
  have usp := ur.rsp.trans b
  have fs : word u 53=c.tp := (congrArg (Value.get 64) (ur.kept 53 (by decide) (by decide) (by decide) (by decide))).trans
    ((congrArg Prod.fst regs.controls).trans p.fs)
  have df : u[22].get 1=0 := (congrArg (Value.get 1) ((ur.kept 22 (by decide) (by decide) (by decide) (by decide)).trans regs.df)).trans p.df
  have ret : (⟨u,z⟩ : Call).Returnable := by
    refine ⟨?_,?_⟩
    · change Readable z (word u 4) 8
      rw [usp];exact caller'.read.sub bb.1 bb.2
    · change (memLoad (metaCallMem v m) (word u 4) 64).toNat<Memory.userLimit
      rw [ur.rsp,metaCallMem,memLoad_memStore_kernel image.code _ _ (by decide) (by decide) _ (wb.memStore _ _)]
      decide
  have pre := parent_meta_pre hp after caller' prior.init ret fs df usp (by omega) cap room
  have upp : ParentStackWords c depth m z := parent_upper_kept hp mem caller (by change off≤stackScratch;omega) put below
  have held : ParentHeld H I d.mem z := by
    intro addr issued unused
    obtain ⟨hi,hu,links⟩ := prior.held addr issued unused
    have oldIssued := hi
    obtain ⟨A,hA,j,hj,e,_⟩ := hi
    obtain ⟨r,hr,_,part,lim⟩ := mem.inv.1.layout.slot_region (show AreaSlot I addr from ⟨A,hA,j,hj,e⟩)
    have field : Within (addr,16) r.range := (show Within (addr,16) (addr,metaBytes) from ⟨Nat.le_refl _,by dsimp [metaBytes];omega⟩).trans part
    refine ⟨oldIssued,hu,(put.load_disj inj (Nat.le_trans field.2 lim) ?_).trans links⟩
    intro w hw
    have sub := within w hw
    exact ⟨Nat.le_trans sub.2 caller.read.1,NumDisjoint.within field
      (show Within w (scratchBase c,stackScratch+8) from ⟨sub.1,Nat.le_trans sub.2 (by dsimp only;omega)⟩)
      (caller.stackRegions r hr)⟩
  have loc {i : Nat} (le : i≤stackScratch) : (c.call.rsp-BitVec.ofNat 64 i).toNat=c.call.rsp.toNat-i :=
    ProvableZdr.Llama2c.rsp_sub_toNat (Nat.le_trans le hp.stack.1)
  have inner := saves.kept put (by
    intro i w hw
    obtain ⟨k,le,dist,addr⟩ := deep w hw
    apply inj.apart (saves.rd i).1 (Nat.le_trans (within w hw).2 caller.read.1)
    right;change w.1.toNat+w.2≤(slot d i).toNat
    rw [slot,p.sp,BitVec.sub_sub,←BitVec.ofNat_add,addr,loc le,loc (by have := i.isLt;change off+8*i.val≤stackScratch;omega)]
    have := i.isLt;have := hp.stack.1;change off+48+w.2≤k at dist;change _≤_- (off+8*i.val);omega)
  have savedMem := mem.inv.2.1.frame inj save (by
    intro w hw;obtain rfl := List.mem_singleton.mp hw
    exact ⟨wa.1,inner_fields hp mem caller (a ▸ aa)⟩)
  have val : word u 13=BitVec.ofNat 64 (sizeClass sc) := by
    rw [ur.units,table];change (memLoad (memStore m (word v 4+16) (word v 7)) _ 16).setWidth 64=_
    rw [(class_load savedMem sc bound).2]
    exact (by decide : ∀ j, j<48 → (BitVec.ofNat 16 (sizeClass j)).setWidth 64=BitVec.ofNat 64 (sizeClass j)) sc bound
  have rq : memLoad z (d.rsp-72) 64=BitVec.ofNat 64 n := by
    have eq : d.rsp-72=word v 4+16 := by rw [regs.stack];bv_omega
    rw [eq]
    apply Eq.trans (push.load_disj (a:=word v 4+16) (n:=64) (inj.of_space save.space) wa.1 ?_)
    · exact (memLoad_memStore_kernel image.code m _ (by decide) (by decide) _ wa).trans (regs.request.trans p.size)
    · intro w hw;obtain rfl := List.mem_singleton.mp hw
      exact ⟨wb.1,.inr (by dsimp only;rw [a,b,loc (by omega),loc (by omega)];have := hp.stack.1;omega)⟩
  exact ⟨u,call,pre,after,ScratchDepth.slot_stores_frame hp mem caller prior.frame put
    (fun w hw => .inl (physical w hw)) rfl,caller',fun hk hn => (upp hk hn).trans (prior.upper hk hn),held,inner,rq,usp,val,
    (congrArg (Value.get 64) (ur.kept 12 (by decide) (by decide) (by decide) (by decide))).trans regs.class12,
    (congrArg (Value.get 64) (ur.kept 14 (by decide) (by decide) (by decide) (by decide))).trans regs.class14,
    (congrArg (Value.get 64) (ur.kept 15 (by decide) (by decide) (by decide) (by decide))).trans regs.context,
    (Prod.ext (congrArg (Value.get 64) (ur.kept 53 (by decide) (by decide) (by decide) (by decide)))
      (congrArg (fun y : Value => mxcsrControlBits (y.get 32)) (ur.kept 39 (by decide) (by decide) (by decide) (by decide)))).trans regs.controls⟩

end ProvableZdr.Mallocng.Malloc.Public
