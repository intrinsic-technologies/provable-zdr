import ProvableZdr.Llama2c.Musl.Fn.SiftFootprint

namespace ProvableZdr.Llama2c.Sift
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.CFG X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img SortTree StackWords

set_option maxHeartbeats 1250000 in
set_option maxRecDepth 8192 in
private theorem epilogue (c : SiftCall) (stack : Stack c) (data : Data c) {last p v m}
    (tree : Path c.root last p) (low : c.ret.toNat < Memory.userLimit)
    (sp : word v 4 = c.table.sp) (ctrl : savedControls v = savedControls c.args)
    (kept : KeptBytes c.entryMem m (c.writes 1280 p)) :
    ∃ o, ExecWithin image 8 (block 12 Fn.sift.b12 v m []) o ∧
      c.Returns o ∧ o.values[22] = v[22] ∧ o.store = m := by
  have room := stack.room
  have rd (i : Slot) := kept.readable (c.enter_kept.readable (room.read i))
  have val (i : Slot) (small : i.val ≤ 6) : memLoad m (slot c.toCall i) 64 =
      readSaved i (c.spills ++ c.locals) (memLoad c.mem (slot c.toCall i) 64) := by
    refine Eq.trans (KeptBytes.load_disj (AllInjective.of_space c.enter_kept.space stack.injective)
      kept (n := 64) (room.read i).1 ?_) (c.saved room i)
    intro w hw
    simp only [SiftCall.writes, List.mem_cons, List.mem_map, List.mem_range] at hw
    rcases hw with rfl | ⟨j,hj,rfl⟩
    · refine ⟨by change c.bottom.toNat+1280 ≤ _; have := stack.write.1; omega, Or.inr ?_⟩
      change c.bottom.toNat+1280 ≤ (slot c.toCall i).toNat
      rw [stack.bottomNat,stack.slotNat]; have := stack.low; omega
    · have bounds := path_inside tree hj
      have apart : (cell c.base (pathIndex p j)).toNat+16 ≤ c.bottom.toNat ∨
          c.bottom.toNat+1336 ≤ (cell c.base (pathIndex p j)).toNat := data.cellApart bounds.2
      refine ⟨(data.read _ bounds.1 bounds.2).1, ?_⟩
      change (slot c.toCall i).toNat+8 ≤ (cell c.base (pathIndex p j)).toNat ∨
        (cell c.base (pathIndex p j)).toNat+16 ≤ (slot c.toCall i).toNat
      have := stack.slotInside i; omega
  have addr (k : Nat) (i : Slot) (eq : k+8*i.val=1016) :
      word v 4+BitVec.ofNat 64 k = slot c.toCall i := sp ▸ localSlot c k i eq
  have target : memLoad m (slot c.toCall (0 : Slot)) 64 = c.ret :=
    (val 0 (by decide)).trans (by simp [SiftCall.spills,SiftCall.locals,readSaved,slot,Call.ret])
  have top : word v 4+1024 = c.rsp+8 := by rw [sp]; change c.rsp-1016+1024 = _; bv_omega
  have done_ : ∃ o, (block 12 Fn.sift.b12 v m []).blockStep image = .done o ∧
      c.Returns o ∧ o.values[22] = v[22] ∧ o.store = m := by
    rw [Thread.blockStep_enter lookup,Fn.sift.b12_eval]
    have a6 : v[4].get 64 + 968 = slot c.toCall (6 : Slot) := addr 968 6 (by decide)
    have a5 : v[4].get 64 + 976 = slot c.toCall (5 : Slot) := addr 976 5 (by decide)
    have a4 : v[4].get 64 + 984 = slot c.toCall (4 : Slot) := addr 984 4 (by decide)
    have a3 : v[4].get 64 + 992 = slot c.toCall (3 : Slot) := addr 992 3 (by decide)
    have a2 : v[4].get 64 + 1000 = slot c.toCall (2 : Slot) := addr 1000 2 (by decide)
    have a1 : v[4].get 64 + 1008 = slot c.toCall (1 : Slot) := addr 1008 1 (by decide)
    have a0 : v[4].get 64 + 1016 = slot c.toCall (0 : Slot) := addr 1016 0 (by decide)
    simp only [a6,a5,a4,a3,a2,a1,a0,rd,target,low,and_self,↓reduceIte,Thread.transfer_returned,Thread.ret_nil]
    exact ⟨_,rfl,⟨rfl,top,val 6 (by decide),val 5 (by decide),val 4 (by decide),
      val 3 (by decide),val 2 (by decide),val 1 (by decide),ctrl⟩,rfl,rfl⟩
  obtain ⟨o,finish,post⟩ := done_
  exact ⟨o,ExecWithin.doneAt lookup finish (by decide : (Fn.sift.counts 12).length ≤ 8),post⟩

def siftSpec : FnSpec KernelData where
  Ctx := SiftCall
  pre c v m := c.Holds v m ∧ Args c ∧ Stack c ∧ Data c ∧ c.ret.toNat < Memory.userLimit ∧ c.args[22].get 1 = 0
  post c o := c.Returns o ∧ o.values[22] = c.args[22] ∧
    ∃ last p, Path c.root last p ∧ Descent c.table c.root last ∧ KeptBytes c.mem o.store (c.writes 1328 p)

def siftContentsSpec : FnSpec KernelData where
  Ctx := SiftCall
  pre := siftSpec.pre
  post c o := c.Returns o ∧ o.values[22] = c.args[22] ∧
    ∃ last p, Path c.root last p ∧ Descent c.table c.root last ∧
      KeptBytes c.mem o.store (c.writes 1328 p) ∧ Rotated c p o.store

def siftBound (c : SiftCall) := 21 + 22*c.table.iterationBound + (4 + (Cycle.bound (Memcpy.bound 256) 16 22 + 1)) + 8

/-- Sift from its actual ABI entry through the comparator loop, the real cycle
callee and the return. Every record outside the chosen descending path is framed. -/
theorem within_contents : SatisfiesWithin image "sift" siftContentsSpec siftBound := by
  rintro c _ _ ⟨⟨rfl,rfl⟩,args,stack,data,low,df⟩
  obtain ⟨start,g,last,p,v,m,enter_,walk,progress,atCycle,tree,descent,dir,ctrl⟩ :=
    toCycle c args stack data
  obtain ⟨w,o,rotation,params,sp,cycleDF,cycleCtrl,frame,content⟩ :=
    rotateBytes c stack data tree atCycle (dir ▸ df) progress.layout progress.stored progress.kept
  have saved := extendCycle stack data tree params (Nat.le_refl 1280) (by decide)
    (afterEntry stack progress.kept p) frame
  obtain ⟨result,exit_,ret,finalDF,mem⟩ := epilogue c stack data tree low sp (cycleCtrl.trans ctrl) saved
  refine ⟨start,result,enter_,((walk.trans rotation).exec exit_).mono ?_,ret,finalDF.trans (cycleDF.trans dir),
    last,p,tree,descent,?_⟩
  · have small := (tree.release_capacity data.rank).1
    unfold siftBound Cycle.bound Memcpy.bound
    omega
  · rw [mem]
    have before := beforeRotation stack progress.kept
    exact ⟨extendCycle stack data tree params (by decide) (Nat.le_refl 1328) (includeStack stack before) frame,
      rotated stack data tree params before content⟩

theorem within : SatisfiesWithin image "sift" siftSpec siftBound := by
  intro c v m pre
  obtain ⟨start,o,ent,run,ret,df,last,path,tree,descent,frame,_⟩ := within_contents c v m pre
  exact ⟨start,o,ent,run,ret,df,last,path,tree,descent,frame⟩

end ProvableZdr.Llama2c.Sift

