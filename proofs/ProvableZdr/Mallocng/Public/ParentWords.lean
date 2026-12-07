import ProvableZdr.Mallocng.Public.ParentInput

namespace ProvableZdr.Mallocng.Malloc.Public
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (Call Range word NumDisjoint KeptBytes)
open ProvableZdr.Llama2c.StackWords (slot ranges save_kept)
open AllocSlot hiding blk

/-- Writes in the current activation's own stack slots or in the allocator. -/
def ParentWrite (c : HeapCall) (H : HeapState) (depth : Nat) (w : Range) : Prop :=
  Below c (entryOffset depth) w ∨ Within w (ctxAddr,ctxSize) ∨ Free.MetaWrite H w

theorem ParentWrite.inner {c H depth w} (pos : 0<depth) (h : ParentWrite c H depth w) : InnerWrite c H w := by
  rcases h with ⟨k,cap,top,addr⟩|body
  · exact .inl ⟨k,cap,by unfold entryOffset at top;omega,addr⟩
  · exact .inr body

theorem parent_spill_at_depth {c d H home sc n depth} (p : ParentInput c home d H sc n depth) {w}
    (hw : w∈ranges d (spills d)) : ScratchDepth.SlotStackStore c (entryOffset depth) w := by
  obtain ⟨⟨j,val⟩,mem,rfl⟩ := List.mem_map.mp hw
  have ne : j≠0 := spill_positive mem
  have low : j.val≠0 := fun eq => ne (Fin.ext eq)
  have k := j.isLt
  have lev := p.levels
  refine ⟨entryOffset depth+8*j.val,by unfold entryOffset;omega,by dsimp;omega,?_⟩
  change slot d j=_
  rw [slot,p.sp,BitVec.sub_sub,BitVec.ofNat_add]

theorem parent_spill_write {c d H home sc n depth} (p : ParentInput c home d H sc n depth) {w}
    (hw : w∈ranges d (spills d)) : Below c (entryOffset depth) w :=
  (parent_spill_at_depth p hw).wide

theorem parent_upper_kept {c H depth m z W home} (hp : HeapPre c c.call.args c.call.mem)
    (mem : MemoryState c m H) (caller : SlotCaller c m H home) (cap : entryOffset depth≤stackScratch)
    (edit : KeptBytes m z W) (writes : ∀ w∈W, ParentWrite c H depth w) :
    ParentStackWords c depth m z := by
  intro k n hk width
  have floor := hp.stack.1
  have ret := hp.ret.1.1
  have loc {i : Nat} (hi : i≤stackScratch) : (c.call.rsp-BitVec.ofNat 64 i).toNat=c.call.rsp.toNat-i :=
    ProvableZdr.Llama2c.rsp_sub_toNat (Nat.le_trans hi floor)
  have pos := loc (Nat.le_trans hk cap)
  have bot : (scratchBase c).toNat=c.call.rsp.toNat-stackScratch := ProvableZdr.Llama2c.rsp_sub_toNat floor
  have full : Within (c.call.rsp-BitVec.ofNat 64 k,n/8) (scratchBase c,stackScratch+8) := by
    constructor <;> dsimp only <;> rw [bot,pos] <;> omega
  have ctx := stack_ext_ctx hp
  apply edit.load_disj mem.inj (by omega)
  intro w hw
  rcases writes w hw with ⟨i,hi,deep,addr⟩|part|insideHeap
  · have atW := loc hi
    rw [←addr] at atW
    exact ⟨by omega,.inr (by dsimp only;omega)⟩
  · exact ⟨Nat.le_trans part.2 (by decide),NumDisjoint.within full part ctx⟩
  · obtain ⟨r,hr,_,part⟩ := insideHeap.region
    exact ⟨Nat.le_trans part.2 (mem.inv.1.regionsLow _ hr),
      NumDisjoint.within full part (caller.stackRegions r hr).symm⟩

/-- All six saves and the ring operation leave every previously held metadata slot in place. -/
theorem parent_reuse_held {c d H home sc n depth J z} (p : ParentInput c home d H sc n depth)
    (state : RingState sc H J) (edits : HeapStores H (saved d) z) : ParentHeld H J d.mem z := by
  intro a issued fresh
  have wf := p.memory.inv.1
  have held := issued
  obtain ⟨A,hA,j,hj,e,_⟩ := issued
  obtain ⟨r,hr,_,part,low⟩ := wf.layout.slot_region (show AreaSlot H a from ⟨A,hA,j,hj,e⟩)
  have links : Within (a,16) (a,metaBytes) := ⟨Nat.le_refl _,by dsimp [metaBytes];omega⟩
  have region := links.trans part
  have save := save_kept d (spills d) d.mem
  obtain ⟨W,body,sites⟩ := edits
  refine ⟨state.issued _ held,state.unlisted fresh,(save.trans body).load_disj p.memory.inj (Nat.le_trans region.2 low) ?_⟩
  intro w hw
  rcases List.mem_append.mp hw with spill|ring
  · have sub := (parent_spill_write p spill).sub p.publicPre
    have ext : Within w (scratchBase c,stackScratch+8) := ⟨sub.1,Nat.le_trans sub.2 (by dsimp only;omega)⟩
    exact ⟨Nat.le_trans sub.2 p.caller.read.1,NumDisjoint.within region ext (p.caller.stackRegions r hr)⟩
  · have below : w.1.toNat+w.2≤Memory.userLimit := by
      rcases (sites w ring).1 with ctx|insideHeap
      · exact Nat.le_trans ctx.2 (by decide)
      · obtain ⟨t,ht,_,inside⟩ := insideHeap.region
        exact Nat.le_trans inside.2 (wf.regionsLow _ ht)
    exact ⟨below,NumDisjoint.within links ⟨Nat.le_refl _,Nat.le_refl _⟩ ((sites w ring).2.heldApart wf held fresh)⟩

theorem parent_reuse_output_at_depth {c d H home sc n depth o J} (p : ParentInput c home d H sc n depth)
    (take : ParentReused c.E d H sc n o J) : ParentOutput c home d H sc n depth o J ∧ HeapFrameW c.H (ownWrites c 720) c.call.mem o.store J := by
  obtain ⟨W,body,sites⟩ := take.edits
  have edits := (save_kept d (spills d) d.mem).trans body
  have all (w) (hw : w∈ranges d (spills d)++W) : ScratchDepth.SlotStore c H (entryOffset depth) w := by
    rcases List.mem_append.mp hw with stk|ring
    · exact .inl (parent_spill_at_depth p stk)
    · exact .inr (sites w ring).1
  obtain ⟨mem,caller⟩ := inner_store_frame p.publicPre p.memory p.caller edits (fun w hw => ParentWrite.inner p.positive (all w hw).wide)
    take.inv take.regions take.allocs take.base
  have cap : entryOffset depth≤stackScratch := by have := p.levels;unfold entryOffset stackScratch;omega
  have init : J.ctx.initDone=1 := by
    obtain ⟨g,i,member,_⟩ := take.chosen
    have val := take.inv.1.init
    rcases val with zero|one
    · obtain ⟨_,metas,_⟩ := take.inv.1.empty zero
      rw [metas] at member
      contradiction
    · exact one
  refine ⟨⟨take.returns,(congrArg (Value.get 1) take.df).trans p.df,mem,caller,
    parent_upper_kept p.publicPre p.memory p.caller cap edits (fun w hw => (all w hw).wide),parent_reuse_held p take.state take.edits,
    fun i hi => take.state.other i (Nat.ne_of_lt hi),take.vacancies,init,.reuse take.pages,.inr take.chosen⟩,ScratchDepth.slot_stores_frame p.publicPre p.memory p.caller p.frame edits all take.regions⟩

theorem parent_reuse_output {c d H home sc n depth o J} (p : ParentInput c home d H sc n depth)
    (take : ParentReused c.E d H sc n o J) : ParentOutput c home d H sc n depth o J :=
  (parent_reuse_output_at_depth p take).1

end ProvableZdr.Mallocng.Malloc.Public
