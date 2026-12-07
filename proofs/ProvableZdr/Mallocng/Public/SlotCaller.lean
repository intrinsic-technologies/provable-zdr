import ProvableZdr.Mallocng.Budget.Public
import ProvableZdr.Mallocng.Public.SlotMemory
import ProvableZdr.Mallocng.Public.SlotReturn

namespace ProvableZdr.Mallocng.Malloc.Public
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (Call word Range NumDisjoint KeptBytes)
open ProvableZdr.Llama2c.StackWords (save_kept ranges slot)
open AllocSlot (saved spills parentClass)

/-- Caller-owned memory needed after alloc_slot pops its public frame. -/
structure SlotCaller (c : HeapCall) (m : KernelData) (H : HeapState) (sc : Nat) : Prop where
  savedClass : memLoad m (c.call.rsp-60) 32=BitVec.ofNat 32 sc
  read : Readable m (scratchBase c) stackScratch
  write : Writable image.code m (scratchBase c) stackScratch
  stackRegions : ∀ r∈H.regions, NumDisjoint r.range (scratchBase c,stackScratch+8)
  tlsRegions : ∀ r∈H.regions, NumDisjoint (c.tp,8) r.range
  errnoRegions : ∀ r∈H.regions, NumDisjoint (errnoAddr c.tp,4) r.range

def ChosenSlot (H : HeapState) (sc n : Nat) (v : ProvableZdr.Llama2c.Regs) : Prop :=
  ∃ (g : Meta) (i : Nat), g∈H.metas ∧ H.active sc=g.addr ∧ g.sc=sc ∧ word v 0=BitVec.ofNat 64 i ∧
    i≤g.lastIdx ∧ g.avail.getLsbD i=false ∧ g.freed.getLsbD i=false ∧
    (∀ t∈H.slots,g.addr=t.owner → i≠t.idx) ∧ UserLayout g n ∧ n+4≤g.stride

/-- The cutoff distinguishes success from a negative index before malloc's block 19. -/
structure SlotBudget (c : HeapCall) (H : HeapState) (v : ProvableZdr.Llama2c.Regs) : Prop extends ReturnBudget c H where
  piece : ((word v 0).setWidth 32).msb = false → PieceCharge c H

private theorem cold_of_meta {E H g} (wf : HeapWF E H) (member : g ∈ H.metas) (original : HeapState) :
    ColdReturn original H := by
  intro zero
  simp only [(wf.empty zero).2.1,List.not_mem_nil] at member

theorem piece_class {n sc} (chosen : ChosenClass n sc) (small : n ≤ 28) : sc ≤ 1 := by
  have bound : (n+3)/16 ≤ 1 := by omega
  have cls : parentClass ((n+3)/16) = (n+3)/16 := by simp [parentClass,show (n+3)/16<10 by omega]
  rcases chosen with same | ⟨limit,_,_,_⟩ <;> omega

theorem SlotBudget.success {c H v E g sc d} (input : SlotInput c sc d)
    (path : Budget.SlotPath sc (request c) c.H H)
    (small : request c ≤ 28 → Budget.SmallSuccess c.H H) (wf : HeapWF E H) (member : g ∈ H.metas) :
    SlotBudget c H v := by
  have charge := Budget.mallocCharge (r:=1)
    (.grouped sc input.small input.chosen path (fun size _ => small size))
  exact ⟨⟨charge.1,cold_of_meta wf member _⟩,fun _ size => charge.2 size (by decide)⟩

theorem SlotBudget.reused {c H v E g} (pages : H.dataPages = c.H.dataPages)
    (loss : Budget.vacancies c.H ≤ Budget.vacancies H + 1) (wf : HeapWF E H) (member : g ∈ H.metas) :
    SlotBudget c H v := by
  have charge := Budget.unchanged (n:=request c) (r:=1) pages loss
  exact ⟨⟨charge.1,cold_of_meta wf member _⟩,
    fun _ small => charge.2 small (by decide)⟩

theorem SlotBudget.failed {c H v sc d} (input : SlotInput c sc d) (pages : H.dataPages ≤ c.H.dataPages+2)
    (init : H.ctx.initDone=1) (negative : ((word v 0).setWidth 32).msb=true) : SlotBudget c H v := by
  have path : Budget.SlotPath sc (request c) c.H H := .refused (I:=H) pages rfl
  exact ⟨⟨Budget.slotNeed path input.chosen input.small,fun zero => by simp [init] at zero⟩,
    fun clear => by simp [negative] at clear⟩

theorem slot19_of_return {c sc d o H} (hp : HeapPre c c.call.args c.call.mem) (input : SlotInput c sc d)
    (ret : d.Returns o) (df : o.values[22].get 1=0) (memory : MemoryState c o.store H)
    (caller : SlotCaller c o.store H sc)
    (budget : SlotBudget c H o.values)
    (choice : ((word o.values 0).setWidth 32).msb=true ∨ ChosenSlot H sc (request c) o.values) :
    Slot19State c o.values o.store H sc := by
  obtain ⟨_,sp,_,bp,_,r13,r14,_,ctl⟩ := ret
  obtain ⟨v,regs,_,bp',r13',r14',_,ctl'⟩ := input.source
  have top : word o.values 4=c.call.rsp-72 := by rw [sp,input.rsp]; bv_omega
  have l : word o.values 4+12=c.call.rsp-60 := by rw [top]; bv_omega
  have push : word o.values 4-8=c.call.rsp-80 := by rw [top]; bv_omega
  have r := stack_within (i:=60) (n:=4) hp (by decide) (by decide)
  have p := stack_within (i:=80) (n:=8) hp (by decide) (by decide)
  exact ⟨⟨memory,top,ctl.trans (ctl'.trans regs.ctl),df,budget.toReturnBudget⟩,budget.piece,(input.chosen.fits input.small).1,l ▸ caller.savedClass,
    l ▸ caller.read.sub r.1 r.2,r14.trans ((congrArg (Value.get 64) r14').trans regs.lock),
    r13.trans ((congrArg (Value.get 64) r13').trans regs.context),bp.trans ((congrArg (Value.get 64) bp').trans regs.req),
    caller.stackRegions,caller.tlsRegions,push ▸ caller.read.sub p.1 p.2,push ▸ caller.write.sub p.1 p.2,choice⟩

theorem outer_stack_regions {c} (hp : HeapPre c c.call.args c.call.mem) {r} (hr : r∈c.H.regions) :
    NumDisjoint r.range (scratchBase c,stackScratch+8) := by
  have stack := (hp.scratchApart (scratchBase c,stackScratch) (by simp [scratch])).2.1 r hr
  have ret := (hp.scratchApart (c.call.rsp,8) (by simp)).2.1 r hr
  have pos := hp.inv.1.regionsPos r hr
  have addr : (scratchBase c).toNat=c.call.rsp.toNat-stackScratch := ProvableZdr.Llama2c.rsp_sub_toNat hp.stack.1
  have low := hp.stack.1
  unfold NumDisjoint at *; change 0<r.range.2 at pos; dsimp only at *; omega

/-- The saved class at RSP-60 precedes the slot call and sits above all
alloc_slot saves. A subsequent write may update a context or allocator field. -/
theorem pure_slot_caller {c sc d m H W} (hp : HeapPre c c.call.args c.call.mem)
    (input : SlotInput c sc d) (regions : H.regions=c.H.regions) (kb : KeptBytes (saved d) m W)
    (sites : ∀ w∈W, SlotWrite c 80 w) : SlotCaller c m H sc := by
  obtain ⟨v,regs,eq,_⟩ := input.source
  have prologue := save_kept c.call (spills c.call) c.call.mem
  have l : word v 4+12=c.call.rsp-60 := by rw [regs.sp]; bv_omega
  have p : word v 4-8=c.call.rsp-80 := by rw [regs.sp]; bv_omega
  have cr := stack_within (i:=60) (n:=4) hp (by decide) (by decide)
  have tag := stack_within (i:=80) (n:=8) hp (by decide) (by decide)
  have top := hp.stack.1
  have address {i : Nat} (bound : i≤stackScratch) : (c.call.rsp-BitVec.ofNat 64 i).toNat=c.call.rsp.toNat-i :=
    ProvableZdr.Llama2c.rsp_sub_toNat (Nat.le_trans bound top)
  have c60 : (c.call.rsp-60).toNat=c.call.rsp.toNat-60 := address (i:=60) (by decide)
  have c80 : (c.call.rsp-80).toNat=c.call.rsp.toNat-80 := address (i:=80) (by decide)
  have wr := prologue.writable (hp.stack.2.2.sub cr.1 cr.2)
  have rd := hp.stack.2.1.sub cr.1 cr.2
  have tagLow := (hp.stack.2.1.sub tag.1 tag.2).1
  have save := KeptBytes.store (saved c.call) (word v 4+12) ((word v 2).setWidth 32)
  have push := KeptBytes.store (memStore (saved c.call) (word v 4+12) ((word v 2).setWidth 32)) (word v 4-8) slotPC
  have classMem : memLoad d.mem (c.call.rsp-60) 32=BitVec.ofNat 32 sc := by
    rw [eq,slotMem,push.load_disj (hp.inj.of_space (prologue.trans save).space) rd.1 (by
      intro w hw; obtain rfl := List.mem_singleton.mp hw; rw [p]
      exact ⟨tagLow,Or.inr (by dsimp only; rw [c60,c80]; unfold stackScratch at top; omega)⟩),
      l,memLoad_memStore_kernel c.E.code _ _ (by decide) (by decide) _ wr,regs.classArg]
    simp
  have inner := save_kept d (spills d) d.mem
  have all := (prologue.trans (save.trans push))
  have first : KeptBytes c.call.mem d.mem (ranges c.call (spills c.call) ++ [(word v 4+12,4),(word v 4-8,8)]) := by rw [eq]; exact all
  have all' := (first.trans inner).trans kb
  refine ⟨?_,all'.readable hp.stack.2.1,hp.code ▸ all'.writable hp.stack.2.2,
    fun r hr => outer_stack_regions hp (regions ▸ hr),fun r hr => ((hp.scratchApart (c.tp,8) (.head _)).2.1 r (regions ▸ hr)).symm,
    fun r hr => ((hp.scratchApart (errnoAddr c.tp,4) (by simp [scratch])).2.1 r (regions ▸ hr)).symm⟩
  rw [(inner.trans kb).load_disj input.inj rd.1]; exact classMem
  intro w hw
  have same (a : Range) : Within a a := ⟨Nat.le_refl _,Nat.le_refl _⟩
  have s : SlotWrite c 80 w := by
    rcases List.mem_append.mp hw with hw|hw
    · obtain ⟨⟨j,x⟩,hj,rfl⟩ := List.mem_map.mp hw
      have hi := j.isLt
      have nz : j.val≠0 := fun e => AllocSlot.spill_positive hj (Fin.ext e)
      exact .inl ⟨80+8*j.val,by unfold stackScratch; omega,by dsimp; omega,by
        change slot d j=_; rw [slot,input.rsp,BitVec.sub_sub,BitVec.ofNat_add]; rfl⟩
    · exact sites w hw
  rcases s with stk|ctx|heap
  · have low := Nat.le_trans (stk.sub hp).2 hp.stack.2.1.1
    obtain ⟨k,hk,width,loc⟩ := stk
    refine ⟨low,Or.inr ?_⟩
    change w.1.toNat+w.2≤(c.call.rsp-60).toNat
    rw [loc,c60,address hk]; omega
  · exact ⟨Nat.le_trans ctx.2 hp.inv.2.1.ctxRW.1.1,
      NumDisjoint.within cr ctx ((hp.scratchApart _ (by simp [scratch])).1)⟩
  · obtain ⟨r,hr,_,inside⟩ := heap.region
    exact ⟨Nat.le_trans inside.2 (hp.inv.1.regionsLow r hr),NumDisjoint.within cr inside
      ((hp.scratchApart _ (by simp [scratch])).2.1 r hr).symm⟩

end ProvableZdr.Mallocng.Malloc.Public
