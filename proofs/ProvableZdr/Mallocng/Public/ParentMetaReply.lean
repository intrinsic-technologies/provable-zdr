import ProvableZdr.Mallocng.Public.ParentMetaCall

namespace ProvableZdr.Mallocng.Malloc.Public
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (Call Regs word NumDisjoint savedControls)
open ProvableZdr.Llama2c.StackWords (slot)
open AllocSlot hiding blk

/-- A successful or failed recursive metadata return retains all previous parent frames. -/
structure ParentAfterMeta (c : HeapCall) (home : Nat) (d : Call) (H : HeapState)
    (sc n depth : Nat) (o : Output) (J : HeapState) : Prop where
  mem : MemoryState c o.store J
  frame : HeapFrameW c.H (ownWrites c 720) c.call.mem o.store J
  caller : SlotCaller c o.store J home
  upper : ParentStackWords c depth d.mem o.store
  held : ParentHeld H J d.mem o.store
  older : ∀ a, H.Issued a → a∉H.metaAddrs++H.freeAddrs → word o.values 0≠0 → a≠word o.values 0
  smaller : ∀ i,i<sc → J.rings i=H.rings i
  vacancies : Budget.vacancies J=Budget.vacancies H
  init : J.ctx.initDone=1
  pages : J.dataPages≤H.dataPages+2
  empty : J.rings sc=[]
  fresh : word o.values 0≠0 → AreaSlot J (word o.values 0) ∧ J.Issued (word o.values 0) ∧
    word o.values 0∉J.metaAddrs++J.freeAddrs
  zero : word o.values 0≠0 → memLoad o.store (word o.values 0) 128=0
  saves : SavedWords d o.store
  sp : word o.values 4=d.rsp-88
  req : memLoad o.store (d.rsp-72) 64=BitVec.ofNat 64 n
  units : word o.values 13=BitVec.ofNat 64 (sizeClass sc)
  class12 : word o.values 12=BitVec.ofNat 64 sc
  class14 : word o.values 14=BitVec.ofNat 64 sc
  context : word o.values 15=ctxAddr
  control : savedControls o.values=savedControls d.args
  df : o.values[22].get 1=0

theorem parent_meta_reply {c home d H sc n depth old u z o J}
    (p : ParentInput c home d H sc n depth) (prior : ParentPrologue c home d H sc depth old)
    (enter : ParentMetaEntry c home d H (freshHeap H old) sc n depth u z)
    (empty : (freshHeap H old).rings sc=[])
    (am : AmPost (parentMetaContext c (freshHeap H old) u z) o J) :
    ParentAfterMeta c home d H sc n depth o J := by
  let ctx := parentMetaContext c (freshHeap H old) u z
  let off := entryOffset depth
  have cap : off+96+amDepth≤stackScratch := by have := p.levels;unfold off entryOffset amDepth stackScratch;omega
  have ctxFrame : MetaCallerFrame ctx o J := by
    refine ⟨am.bytes.live enter.pre.inv.1,?_,fun _ hi hu => am.bytes.held hi hu,?_⟩
    · intro r hr kind w hw
      obtain rfl := List.mem_singleton.mp hw
      exact am.bytes r.range (.group hr kind ⟨Nat.le_refl _,Nat.le_refl _⟩)
    · intro w _ pos rd apart r hr
      exact am.placement.apart rd pos apart hr (am.inv.regionPos hr)
  have view := meta_return_view_at (d:=ctx) p.publicPre rfl rfl rfl enter.sp (by omega) cap enter.mem enter.caller am ctxFrame
  have held (a) (issued : H.Issued a) (fresh : a∉H.metaAddrs++H.freeAddrs) := enter.held a issued fresh
  obtain ⟨_,sp,_,_,c12,u13,c14,c15,ctl⟩ := am.returns
  have retSp : word o.values 4=d.rsp-88 := by
    change word o.values 4=word u 4+8 at sp
    rw [sp,enter.sp,p.sp,BitVec.ofNat_add];bv_omega
  have dslot (i : Fin 7) : slot d i=c.call.rsp-BitVec.ofNat 64 (off+8*i.val) := by
    rw [slot,p.sp,BitVec.sub_sub,BitVec.ofNat_add]
  have saved : SavedWords d o.store := by
    refine ⟨?_,?_⟩
    · intro i
      have sub := stack_within (i:=off+8*i.val) (n:=8) p.publicPre (by unfold off entryOffset;omega)
        (by have := i.isLt;omega)
      rw [dslot];exact view.caller.read.sub sub.1 sub.2
    · intro i
      apply Eq.trans _ (enter.saves.val i)
      rw [dslot];exact view.load (by have := i.isLt;omega) (by omega)
  have requestLoc : d.rsp-72=c.call.rsp-BitVec.ofNat 64 (off+72) := by
    rw [p.sp,BitVec.sub_sub,BitVec.ofNat_add];rfl
  have tight := ScratchDepth.meta_return_frame (d:=ctx) enter.frame am rfl enter.sp
    (Nat.le_trans (by decide : 720≤stackScratch) p.publicPre.stack.1) (ScratchDepth.malloc_meta_scratch_le p.levels)
  refine ⟨view.memory,tight,view.caller,fun hk hn => (view.load (by omega) hn).trans (enter.upper hk hn),?_,?_,
    fun i hi => (congrFun am.rel.rings i).trans (prior.ring.other i (Nat.ne_of_lt hi)),
    (Budget.metadata_vacancies am).trans prior.vacancies,am.rel.init,?_,
    (congrFun am.rel.rings sc).trans empty,am.rel.fresh,am.zero,saved,retSp,?_,
    u13.trans enter.units,c12.trans enter.class12,c14.trans enter.class14,c15.trans enter.context,ctl.trans enter.control,am.df⟩
  · intro a hi hu
    obtain ⟨ih,uh,links⟩ := held a hi hu
    obtain ⟨remain,unlisted,_⟩ := am.rel.heldSlot ih uh
    exact ⟨remain,unlisted,(am.bytes.links ih uh).trans links⟩
  · intro a hi hu
    obtain ⟨ih,uh,_⟩ := held a hi hu
    exact (am.rel.heldSlot ih uh).2.2
  · have growth := am.dataPages
    cases old <;> exact growth
  · apply Eq.trans _ enter.req
    rw [requestLoc];exact view.load (by omega) (by omega)

end ProvableZdr.Mallocng.Malloc.Public
