import ProvableZdr.Mallocng.Public.SlotCaller

namespace ProvableZdr.Mallocng.Malloc.Public
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (Call Regs word Range NumDisjoint KeptBytes savedControls)
open ProvableZdr.Llama2c.StackWords (slot)
open AllocSlot hiding blk
open Prelude.Execution.CallingConvention (mxcsrControlBits)

structure MetaPrior (c : HeapCall) (sc : Nat) (d : Call) (u : Regs) (m : KernelData) (H : HeapState) : Prop where
  caller : SlotCaller c m H sc
  saves : SavedWords d m
  req : memLoad m (c.call.rsp-152) 64=word c.call.args 7
  units : word u 13=BitVec.ofNat 64 (sizeClass sc)
  class12 : word u 12=BitVec.ofNat 64 sc
  class14 : word u 14=BitVec.ofNat 64 sc
  context : word u 15=ctxAddr
  control : savedControls u=savedControls d.args
  sp : word u 4=c.call.rsp-176

theorem inner_slot_addr {c sc d} (input : SlotInput c sc d) (i : Fin 7) :
    slot d i=c.call.rsp-BitVec.ofNat 64 (80+8*i.val) := by
  rw [slot,input.rsp,BitVec.sub_sub,BitVec.ofNat_add]; rfl

set_option maxRecDepth 8192 in
theorem meta_prior {c sc d old v u} (hp : HeapPre c c.call.args c.call.mem)
    (input : SlotInput c sc d) (needs : NeedsGroup c.H sc old) (regs : DequeuedRegs d sc v)
    (inv : HeapInv c.E (freshMem d old) (freshHeap c.H old)) (inj : ProvableZdr.Llama2c.AllInjective (freshMem d old))
    (saves : SavedWords d (freshMem d old)) (ur : MetaCallRegs v (freshMem d old) u) :
    MetaPrior c sc d u (metaCallMem v (freshMem d old)) (freshHeap c.H old) := by
  let H := freshHeap c.H old
  let m := freshMem d old
  have regions : H.regions=c.H.regions := by cases old <;> rfl
  have history : ∃ W, KeptBytes (saved d) m W ∧ ∀ w∈W, SlotWrite c 80 w := by
    cases needs with
    | empty => exact ⟨[],KeptBytes.refl _ _,by simp⟩
    | exhausted g hg hc ring _ _ =>
      subst sc
      exact ⟨_,dequeue_kept _ g,fun w hw => .inr (dequeue_footprint hp hg (ring ▸ List.mem_cons_self) hw)⟩
  obtain ⟨W,kb,sites⟩ := history
  have start := pure_slot_caller hp input (H:=H) regions kb sites
  have sp : word v 4=c.call.rsp-168 := by rw [regs.stack,input.rsp,BitVec.sub_sub]; rfl
  have a : word v 4+16=c.call.rsp-152 := by rw [sp]; bv_omega
  have b : word v 4-8=c.call.rsp-176 := by rw [sp,BitVec.sub_sub]; rfl
  have save := KeptBytes.store m (word v 4+16) (word v 7)
  have push := KeptBytes.store (saveRequest v m) (word v 4-8) (0x4075e7:BitVec 64)
  have put := save.trans push
  have deep (w : Range) (hw : w∈[(word v 4+16,8),(word v 4-8,8)]) : Below c 128 w := by
    rcases List.mem_cons.mp hw with rfl|rest
    · exact ⟨152,by decide,by change 128+8≤152; decide,a⟩
    · obtain rfl := List.mem_singleton.mp rest
      exact ⟨176,by decide,by change 128+8≤176; decide,b⟩
  have caller := pure_slot_caller hp input regions (kb.trans put) (by
    intro w hw
    rcases List.mem_append.mp hw with hw|hw
    · exact sites w hw
    · obtain ⟨k,le,dist,loc⟩ := deep w hw
      exact .inl ⟨k,le,by omega,loc⟩)
  have addr {k : Nat} (le : k≤stackScratch) : (c.call.rsp-BitVec.ofNat 64 k).toNat=c.call.rsp.toNat-k :=
    ProvableZdr.Llama2c.rsp_sub_toNat (Nat.le_trans le hp.stack.1)
  have inner := saves.kept put (by
    intro i w hw
    obtain ⟨k,le,dist,loc⟩ := deep w hw
    apply inj.apart (saves.rd i).1 (Nat.le_trans ((deep w hw).sub hp).2 hp.stack.2.1.1)
    right; change w.1.toNat+w.2≤(slot d i).toNat
    rw [inner_slot_addr input,addr (by have := i.isLt; unfold stackScratch; omega),loc,addr le]
    have := i.isLt; have := hp.stack.1; omega)
  have aa : Within (word v 4+16,8) (scratchBase c,stackScratch) := a ▸ stack_within hp (by decide) (by decide)
  have bb : Within (word v 4-8,8) (scratchBase c,stackScratch) := b ▸ stack_within hp (by decide) (by decide)
  have wr := start.write.sub aa.1 aa.2
  have aj : (c.call.rsp-152).toNat=c.call.rsp.toNat-152 := addr (k:=152) (by decide)
  have bj : (c.call.rsp-176).toNat=c.call.rsp.toNat-176 := addr (k:=176) (by decide)
  have cls := (input.chosen.fits input.small).1
  have savedMem := inv.2.1.frame inj save (by
    intro w hw; obtain rfl := List.mem_singleton.mp hw
    exact ⟨wr.1,scratch_fields hp inv.1 regions aa⟩)
  have table : ∀ i, i<48 → sizeClassesAddr+(BitVec.ofNat 64 i <<< 1)=sizeClassesAddr+BitVec.ofNat 64 (2*i) := by decide
  refine ⟨caller,inner,?_,?_,(congrArg (Value.get 64) (ur.kept 12 (by decide) (by decide) (by decide) (by decide))).trans regs.class12,
    (congrArg (Value.get 64) (ur.kept 14 (by decide) (by decide) (by decide) (by decide))).trans regs.class14,
    (congrArg (Value.get 64) (ur.kept 15 (by decide) (by decide) (by decide) (by decide))).trans regs.context,
    (show savedControls u=savedControls v from Prod.ext
      (congrArg (Value.get 64) (ur.kept 53 (by decide) (by decide) (by decide) (by decide)))
      (congrArg (fun t : Value => mxcsrControlBits (t.get 32)) (ur.kept 39 (by decide) (by decide) (by decide) (by decide)))).trans regs.controls,
    ur.rsp.trans b⟩
  · change memLoad (memStore (saveRequest v m) (word v 4-8) (0x4075e7:BitVec 64)) _ 64=_
    rw [←a,push.load_disj (a:=word v 4+16) (n:=64) (inj.of_space save.space) wr.1 (by
      intro w hw; obtain rfl := List.mem_singleton.mp hw
      exact ⟨Nat.le_trans bb.2 start.read.1,Or.inr (by dsimp only; rw [a,b,aj,bj]; have := hp.stack.1; unfold stackScratch at this; omega)⟩)]
    exact (memLoad_memStore_kernel image.code m _ (by decide) (by decide) _ wr).trans (regs.request.trans input.size)
  · rw [ur.units,regs.class14,table _ cls]
    change (memLoad (memStore m (word v 4+16) (word v 7)) _ 16).setWidth 64=_
    rw [(class_load savedMem _ cls).2]
    exact (by decide : ∀ j, j<48 → (BitVec.ofNat 16 (sizeClass j)).setWidth 64=BitVec.ofNat 64 (sizeClass j)) sc cls

end ProvableZdr.Mallocng.Malloc.Public
