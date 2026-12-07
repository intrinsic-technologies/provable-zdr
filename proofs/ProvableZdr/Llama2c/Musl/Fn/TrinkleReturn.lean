import ProvableZdr.Llama2c.Musl.Fn.TrinkleInput
import ProvableZdr.Llama2c.Img.Evals475

namespace ProvableZdr.Llama2c.Trinkle
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.CFG X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img SortTree StackWords

/-- These seven words are sufficient for the direct RET and the tail jump to sift. -/
structure Saved (c : TrinkleCall) (m : KernelData) : Prop where
  read : ∀ i : Slot, i.val ≤ 6 → Readable m (slot c.toCall i) 8
  value : ∀ i : Slot, i.val ≤ 6 → memLoad m (slot c.toCall i) 64 =
    readSaved i (c.spills++c.locals) (memLoad c.mem (slot c.toCall i) 64)

theorem Saved.fromEntry {c} (s : Stack c) : Saved c c.entryMem :=
  ⟨fun i _ => c.entryFrame.readable (s.room.read i),fun i _ => c.saved s i⟩

theorem Saved.keep {c m m' W} (h : Saved c m) (k : KeptBytes m m' W)
    (apart : ∀ i : Slot, i.val ≤ 6 → ∀ r ∈ W, Apart m (slot c.toCall i) 8 r.1 r.2) : Saved c m' :=
  ⟨fun i hi => k.readable (h.read i hi),fun i hi => (k.load (n:=64) (h.read i hi).1 (apart i hi)).trans (h.value i hi)⟩

theorem Saved.ret {c m} (h : Saved c m) : memLoad m (slot c.toCall (0 : Slot)) 64=c.ret :=
  (h.value 0 (by decide)).trans (by simp [TrinkleCall.spills,TrinkleCall.locals,readSaved,slot,Call.ret])

theorem Saved.afterSearch {c m} (s : Stack c) (search : KeptBytes c.entryMem m c.table.writes) :
    Saved c m := by
  apply (Saved.fromEntry s).keep search
  intro i small r hr
  obtain ⟨a,rfl⟩ := Table.rangeOfMem hr
  apply Apart.of_space' c.entryFrame.space (s.injective.apart (s.room.read i).1 (s.scratchRead a).1 (Or.inr ?_))
  change (c.table.range a).1.toNat+(c.table.range a).2 ≤ (slot c.toCall i).toNat
  obtain ⟨addr,n⟩ := s.scratchNat a
  have := s.low; have := s.bottomNat; have := s.slotNat i; have := a.inside; omega

theorem beforeEpilogue {c m} (s : Stack c) (search : KeptBytes c.entryMem m c.table.writes) :
    KeptBytes c.mem m [(c.bottom,1360)] := by
  have init := (KeptBytes.refl c.mem [(c.bottom,1360)]).absorb c.entryFrame (by
    intro r hr; obtain ⟨⟨i,x⟩,mem,rfl⟩ := List.mem_map.mp hr
    exact ⟨_,.head _,(s.slotInside i).1,s.positiveInside i (c.positive _ mem),s.write.1⟩)
  apply init.absorb search
  intro r hr; obtain ⟨a,rfl⟩ := Table.rangeOfMem hr
  obtain ⟨addr,n⟩ := s.scratchNat a
  exact ⟨_,.head _,show c.bottom.toNat ≤ (c.table.range a).1.toNat by omega,
    show (c.table.range a).1.toNat+(c.table.range a).2 ≤ c.bottom.toNat+1360 by have := a.inside; omega,s.write.1⟩

set_option maxRecDepth 8192 in
theorem directReturn (c : TrinkleCall) {v m} (sp : word v 4=c.table.sp) (ctrl : savedControls v=savedControls c.args)
    (saved : Saved c m) (low : c.ret.toNat < Memory.userLimit) :
    ∃ o, ExecWithin image 8 (block 20 Fn.trinkle.b20 v m []) o ∧ c.Returns o ∧ o.values[22]=v[22] ∧ o.store=m := by
  have addr (k : Nat) (i : Slot) (eq : k+8*i.val=1048) :
      word v 4+BitVec.ofNat 64 k=slot c.toCall i := sp ▸ localSlot c k i eq
  have top : word v 4+1056=c.rsp+8 := by rw [sp]; change c.rsp-1048+1056=c.rsp+8; bv_omega
  have terminal : ∃ o, (block 20 Fn.trinkle.b20 v m []).blockStep image = .done o ∧ c.Returns o ∧
      o.values[22]=v[22] ∧ o.store=m := by
    rw [Thread.blockStep_enter lookup,Fn.trinkle.b20_eval]
    have a6 : v[4].get 64+1000=slot c.toCall (6 : Slot) := addr 1000 6 (by decide)
    have a5 : v[4].get 64+1008=slot c.toCall (5 : Slot) := addr 1008 5 (by decide)
    have a4 : v[4].get 64+1016=slot c.toCall (4 : Slot) := addr 1016 4 (by decide)
    have a3 : v[4].get 64+1024=slot c.toCall (3 : Slot) := addr 1024 3 (by decide)
    have a2 : v[4].get 64+1032=slot c.toCall (2 : Slot) := addr 1032 2 (by decide)
    have a1 : v[4].get 64+1040=slot c.toCall (1 : Slot) := addr 1040 1 (by decide)
    have a0 : v[4].get 64+1048=slot c.toCall (0 : Slot) := addr 1048 0 (by decide)
    simp only [a6,a5,a4,a3,a2,a1,a0,saved.read _ (by decide : (6:Slot).val ≤ 6),
      saved.read _ (by decide : (5:Slot).val ≤ 6),saved.read _ (by decide : (4:Slot).val ≤ 6),
      saved.read _ (by decide : (3:Slot).val ≤ 6),saved.read _ (by decide : (2:Slot).val ≤ 6),
      saved.read _ (by decide : (1:Slot).val ≤ 6),saved.read _ (by decide : (0:Slot).val ≤ 6),
      saved.ret,low,and_self,↓reduceIte,Thread.transfer_returned,Thread.ret_nil]
    exact ⟨_,rfl,⟨rfl,top,saved.value 6 (by decide),saved.value 5 (by decide),saved.value 4 (by decide),
      saved.value 3 (by decide),saved.value 2 (by decide),saved.value 1 (by decide),ctrl⟩,rfl,rfl⟩
  obtain ⟨o,done_,ret⟩ := terminal
  exact ⟨o,ExecWithin.doneAt lookup done_ (by decide : (Fn.trinkle.counts 20).length ≤ 8),ret⟩

/-- The trusted direct return applies both to a one-tree forest and when the
previous root compares less than or equal to the initial root. -/
def CanSkip (c : TrinkleCall) := c.trust=true ∧ ∀ prev rest, c.earlier=prev::rest → ¬ c.table.beats prev.root c.root.root

theorem Trace.skip {t u earlier trust path last out repair} (tr : Trace t u earlier trust path last out repair)
    (yes : trust=true) (guard : ∀ prev rest, earlier=prev::rest → ¬ t.beats prev.root t.root.root) :
    repair=false := by
  cases tr with
  | stop why how => rw [how,yes]; rfl
  | move adj lt why more => exact False.elim (guard _ _ rfl why.1)

def directSpec : FnSpec KernelData where
  Ctx := TrinkleCall
  pre c v m := c.Holds v m ∧ Args c ∧ Stack c ∧ Data c ∧ c.ret.toNat < Memory.userLimit ∧ CanSkip c
  post c o := c.Returns o ∧ o.values[22]=c.args[22] ∧ KeptBytes c.mem o.store [(c.bottom,1360)]

/-- Entry to RET for the trusted no-movement case. The token records stay unchanged. -/
theorem within_direct : SatisfiesWithin image "trinkle" directSpec (fun c => 24+22*c.table.passBound+8) := by
  rintro c _ _ ⟨⟨rfl,rfl⟩,args,stack,data,low,yes,guard⟩
  obtain ⟨start,w,last,mask,out,repair,v,m,entry,steps,run,live,count,tr,bound,unique,inside,len,df,ctrl⟩ :=
    toEpilogue c stack data args
  have how := tr.skip yes guard
  subst repair
  obtain ⟨o,done_,ret,df',store⟩ := directReturn c live.sp ctrl (Saved.afterSearch stack run.frame) low
  exact ⟨start,o,entry,steps.exec done_,ret,df'.trans df,store ▸ beforeEpilogue stack run.frame⟩

end ProvableZdr.Llama2c.Trinkle
