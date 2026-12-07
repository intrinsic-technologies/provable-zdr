import ProvableZdr.Mallocng.Public.ParentPair

namespace ProvableZdr.Mallocng.Malloc.Public
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (Call Regs word NumDisjoint savedControls)
open ProvableZdr.Llama2c.StackWords (slot)
open AllocSlot hiding blk
open Prelude.Execution.CallingConvention (mxcsrControlBits)

/-- The recursive activation has received an unlisted slot and stored its pointer twice at rsp. -/
structure ParentIssued (c : HeapCall) (home : Nat) (d : Call) (H J : HeapState)
    (sc n depth : Nat) (v : Regs) (m : KernelData) : Prop extends ParentPair c home d H J n depth m where
  older : ∀ a, H.Issued a → a∉H.metaAddrs++H.freeAddrs → a≠word v 5
  smaller : ∀ i,i<sc → J.rings i=H.rings i
  vacancies : Budget.vacancies J=Budget.vacancies H
  init : J.ctx.initDone=1
  pages : J.dataPages≤H.dataPages+2
  empty : J.rings sc=[]
  issued : J.Issued (word v 5)
  unlisted : word v 5∉J.metaAddrs++J.freeAddrs
  zero : memLoad m (word v 5) 128=0
  pair : memLoad m (word v 4) 128=pairOf (word v 5)
  class12 : word v 12=BitVec.ofNat 64 sc
  class14 : word v 14=BitVec.ofNat 64 sc
  stride : word v 13=BitVec.ofNat 64 (16*sizeClass sc)
  ctx : word v 15=ctxAddr
  control : savedControls v=savedControls d.args
  df : v[22].get 1=0
  sp : word v 4=d.rsp-88
  site : RecursiveSite J m (word v 4)
  stack : SlotStack d J

theorem parent_stack_at {c home d H J sc n depth m rsp} (p : ParentInput c home d H sc n depth)
    (caller : SlotCaller c m J home) (sp : rsp=d.rsp-88) :
    SlotStack d J ∧ RecursiveSite J m rsp := by
  let off := entryOffset depth
  have cap : off+184≤stackScratch := by have := p.levels;unfold off entryOffset stackScratch;omega
  have hp := p.publicPre
  have top : rsp=c.call.rsp-BitVec.ofNat 64 (off+88) := by rw [sp,p.sp,BitVec.sub_sub,BitVec.ofNat_add];rfl
  have win : rsp-96=c.call.rsp-BitVec.ofNat 64 (off+184) := by rw [top,BitVec.sub_sub,BitVec.ofNat_add,BitVec.ofNat_add];bv_omega
  have sub : Within (recursiveWindow rsp) (scratchBase c,stackScratch) := by
    unfold recursiveWindow;rw [win];exact stack_within hp (by omega) cap
  have same (w : ProvableZdr.Llama2c.Range) : Within w w := ⟨Nat.le_refl _,Nat.le_refl _⟩
  have ext {w : ProvableZdr.Llama2c.Range} (h : Within w (scratchBase c,stackScratch)) : Within w (scratchBase c,stackScratch+8) :=
    ⟨h.1,Nat.le_trans h.2 (by dsimp only;omega)⟩
  have apart := hp.scratchApart (scratchBase c,stackScratch) (by simp [scratch])
  have pos := top ▸ (ProvableZdr.Llama2c.rsp_sub_toNat (Nat.le_trans (by omega : off+88≤stackScratch) hp.stack.1))
  refine ⟨{p.stack with regions:=?_},⟨by have := hp.stack.1;omega,sp ▸ (metaFrame_aligned d.rsp p.stack.depth).2 p.stack.align,
    caller.read.sub sub.1 sub.2,caller.write.sub sub.1 sub.2,NumDisjoint.within (same _) sub apart.1.symm,
    fun r hr => NumDisjoint.within (same _) (ext sub) (caller.stackRegions r hr),
    fun f hf => NumDisjoint.within (same _) sub (apart.2.2 f hf)⟩⟩
  intro r hr i
  have loc : slot d i=c.call.rsp-BitVec.ofNat 64 (off+8*i.val) := by rw [slot,p.sp,BitVec.sub_sub,BitVec.ofNat_add]
  rw [loc];exact NumDisjoint.within (same _) (ext (stack_within hp (by unfold off entryOffset;omega) (by have := i.isLt;omega)))
    (caller.stackRegions r hr)

theorem parent_meta_issued {c home d H sc n depth o J} (p : ParentInput c home d H sc n depth)
    (a : ParentAfterMeta c home d H sc n depth o J) (nz : word o.values 0≠0) (s : Frames) :
    ∃ w z, (AllocSlot.blk 132 Fn.alloc_slot.b132 o.values o.store s).blockStep image =
      .next (AllocSlot.blk 133 Fn.alloc_slot.b133 w z s) ∧ ParentIssued c home d H J sc n depth w z := by
  let addr := word o.values 0
  let z := memStore o.store (word o.values 4) (pairOf addr)
  obtain ⟨stack,site⟩ := parent_stack_at p a.caller a.sp
  have part : Within (word o.values 4,16) (word o.values 4-8,40) := by
    have := site.window.words.1;constructor <;> dsimp only <;> omega
  have sub := part.trans site.inside
  have wr := site.wr.sub sub.1 sub.2
  obtain ⟨w,step,rbp,stride,kept⟩ := b132_step o.values o.store s wr site.align
  have go : (AllocSlot.blk 132 Fn.alloc_slot.b132 o.values o.store s).blockStep image =
      .next (AllocSlot.blk 133 Fn.alloc_slot.b133 w z s) := by simpa only [z,addr,pairOf,ite_eq_right nz] using step
  have pair := parent_pair p a (pairOf addr)
  have keep (j : Nat) (hj : j<Reg.count := by decide) (h5 : j≠5 := by decide) (h13 : j≠13 := by decide)
      (h19 : j≠19 := by decide) (h24 : j≠24 := by decide) := kept j hj h5 h13 h19 h24
  have kv (j : Nat) (hj : j<Reg.count := by decide) (h5 : j≠5 := by decide) (h13 : j≠13 := by decide)
      (h19 : j≠19 := by decide) (h24 : j≠24 := by decide) := congrArg (Value.get 64) (keep j hj h5 h13 h19 h24)
  have sp : word w 4=d.rsp-88 := (kv 4).trans a.sp
  obtain ⟨stack',site'⟩ := parent_stack_at p pair.caller sp
  obtain ⟨area,issued,unlisted⟩ := a.fresh nz
  obtain ⟨r,hr,_,field,low⟩ := a.mem.inv.1.layout.slot_region area
  have links := (show Within (addr,16) (addr,metaBytes) from ⟨Nat.le_refl _,by dsimp [metaBytes];omega⟩).trans field
  have keptLinks : memLoad z addr 128=memLoad o.store addr 128 :=
    (ProvableZdr.Llama2c.KeptBytes.store o.store (word o.values 4) (pairOf addr)).load_disj a.mem.inj (Nat.le_trans links.2 low) (by
      intro w hw;obtain rfl := List.mem_singleton.mp hw;exact ⟨wr.1,NumDisjoint.within links sub (site.regions r hr)⟩)
  have cls := (p.classOf.fits p.small).1
  have val : ∀ j, j<48 → ((BitVec.ofNat 64 (sizeClass j)).setWidth 32 <<< 4).signExtend 64=BitVec.ofNat 64 (16*sizeClass j) := by decide
  refine ⟨w,z,go,pair,fun t hi hu => rbp ▸ a.older t hi hu nz,a.smaller,a.vacancies,a.init,a.pages,a.empty,
    rbp ▸ issued,rbp ▸ unlisted,rbp ▸ keptLinks.trans (a.zero nz),?_,(kv 12).trans a.class12,(kv 14).trans a.class14,
    stride.trans (a.units ▸ val sc cls),(kv 15).trans a.context,?_,(congrArg (Value.get 1) (keep 22)).trans a.df,sp,site',stack'⟩
  · rw [show word w 4=word o.values 4 from kv 4,rbp]
    exact memLoad_memStore_kernel image.code o.store _ (by decide) (by decide) _ wr
  · exact (Prod.ext (kv 53) (congrArg (fun y : Value => mxcsrControlBits (y.get 32)) (keep 39))).trans a.control

end ProvableZdr.Mallocng.Malloc.Public
