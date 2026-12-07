import ProvableZdr.Llama2c.Compute.Forward.Heads.FromCache

namespace ProvableZdr.Llama2c.Compute.Forward.Heads
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.forward
open Scores (atBlock)
open AttentionNorm
private noncomputable abbrev img := Img.image
private noncomputable abbrev π := Img.place_forward
set_option maxRecDepth 16000

def Layout.writes (b : Layout) (pos : Nat) : Nat → Nat → List Range
  | 0,_ => []
  | more+1,i => (b.footprint i pos ++ [(b.sp+72,4)]) ++ b.writes pos more (i+1)

theorem Located.writesFrom {b w n} (r : Located b w n) (pos more i : Nat) :
    Layer.writesFrom w n pos more i=b.writes pos more i := by
  induction more generalizing i with
  | zero => rfl
  | succ more ih => unfold Layer.writesFrom Layout.writes; rw [ih]; unfold Layer.stepWrites; rw [r.writes,r.sp]

def throughHeads (v : Regs) (m : KernelData) (layer pos : Nat) (file q s : BitVec 64) :=
  toHeadWrites v m layer pos file q s ++ (layout (queryArgs v m) m layer).writes pos 32 0

structure Completed (v w : Regs) (m : KernelData) (layer pos : Nat) : Prop where
  model : word w 3=QKV.model v m
  sp : word w 4=word v 4
  width : word w 9=128
  dim : word w 12=4096
  scoreEnd : word w 13=WeightedSum.cursor ((layout (queryArgs v m) m layer).score 31) 4 (pos+1)
  residual : word w 14=word v 14
  model15 : word w 15=QKV.model v m
  df : w[22]=v[22]
  controls : savedControls w=savedControls v

theorem allHeads {cost : Nat} (fill : SatisfiesWithin img "memset" (WeightedSum.Clear.spec img.code) (fun _ => cost))
    {start budget v a m k layer pos file q s} (h : QKV.HeadInputs (queryArgs v m) a m k layer pos)
    (rows : RowsFrom start budget v a m k layer pos file q s) (u : QuantInput v m pos q s)
    (hl : HeadLayout v m layer pos file q s) (d : Data v m layer pos file q s)
    (f : KeptBytes m k (toHeadWrites v m layer pos file q s)) (ctrl : Rope.Powf.DefaultControl v) :
    ∃ w n, StepsLe img (32*Layer.costPerHead cost pos+8) (atBlock 46 (b46 π) a k) (atBlock 99 (b99 π) w n) ∧
      Completed v w m layer pos ∧ KeptBytes k n ((layout (queryArgs v m) m layer).writes pos 32 0) := by
  obtain ⟨input,outer,_⟩ := fromCache h rows u hl d f ctrl
  obtain ⟨w,n,run,r,g,_⟩ := Layer.handoff fill input outer
  have loc := located h
  have sp : word (queryArgs v m) 4=word v 4 := by simp [word,queryArgs]
  have model : QKV.model (queryArgs v m) m=QKV.model v m := by unfold QKV.model; rw [sp]
  have x : word w 14=word v 14 := by rw [r.residual,h.sp,h.residual]; simp [word,queryArgs]
  exact ⟨w,n,run,⟨r.model.trans (h.model.trans model),r.sp.trans (h.sp.trans sp),r.width,r.dim,
    (loc.score 31) ▸ r.scoresEnd,x,r.savedModel.trans (h.model.trans model),
    by simpa [queryArgs] using r.df.trans h.df,by simpa [savedControls,queryArgs] using r.controls.trans h.controls⟩,
    (loc.writesFrom pos 32 0) ▸ g⟩

/-- Recover the descriptor and layer displacement from the actual head
    entry and the suffix of writes made while visiting all 32 heads. -/
def FromHeadZero (start : Thread KernelData) (budget : Nat) (v : Regs) (m n : KernelData)
    (layer pos : Nat) : Prop :=
  ∃ a k, StepsLe img budget start (atBlock 46 (b46 π) a k) ∧ QKV.HeadInputs (queryArgs v m) a m k layer pos ∧
    KeptBytes k n ((layout (queryArgs v m) m layer).writes pos 32 0)

/-- Execute the attention reduction, QKV, rotary, cache installation and
    every attention head before the block-99 output quantizer. -/
theorem fromReduction {cost : Nat} (fill : SatisfiesWithin img "memset" (WeightedSum.Clear.spec img.code) (fun _ => cost))
    {v m layer pos file q s} (p : AttentionNorm.Input v m) (u : QuantInput v m pos q s)
    (hl : HeadLayout v m layer pos file q s) (weights : LayerWeights v m layer)
    (d : Data v m layer pos file q s) (ctrl : Rope.Powf.DefaultControl v) :
    ∃ w n, StepsLe img (101829521+32*Layer.costPerHead cost pos) (atBlock 7 (b7 π) v m) (atBlock 99 (b99 π) w n) ∧
      Completed v w m layer pos ∧ FromHeadZero (atBlock 7 (b7 π) v m) 101829513 v m n layer pos ∧
      KeptBytes m n (throughHeads v m layer pos file q s) := by
  obtain ⟨a,k,pre,h,rows,f⟩ := toHeads p u hl weights ctrl
  obtain ⟨w,n,rest,out,g⟩ := allHeads fill h rows u hl d f ctrl
  exact ⟨w,n,(pre.trans rest).mono (by omega),out,⟨a,k,pre,h,g⟩,f.trans g⟩

theorem fromNextLayer {cost : Nat} (fill : SatisfiesWithin img "memset" (WeightedSum.Clear.spec img.code) (fun _ => cost))
    {v m layer pos file q s} (start : NextInput v m) (p : AttentionNorm.Input (layerArgs v m) (Layers.saveLayer v m))
    (u : QuantInput (layerArgs v m) (Layers.saveLayer v m) pos q s)
    (hl : HeadLayout (layerArgs v m) (Layers.saveLayer v m) layer pos file q s)
    (d : Data (layerArgs v m) (Layers.saveLayer v m) layer pos file q s)
    (model : word v 7=QKV.model v m) (index : word v 8=BitVec.ofNat 64 (layer*4096)) (ctrl : Rope.Powf.DefaultControl v) :
    let a := layerArgs v m; let k := Layers.saveLayer v m
    ∃ w n, StepsLe img (101829529+32*Layer.costPerHead cost pos) (atBlock 152 (b152 π) v m) (atBlock 99 (b99 π) w n) ∧
      Completed a w k layer pos ∧ FromHeadZero (atBlock 152 (b152 π) v m) 101829521 a k n layer pos ∧
      KeptBytes m n ([(word v 4+44,4)] ++ throughHeads a k layer pos file q s) := by
  obtain ⟨a,k,pre,h,rows,f,_⟩ := nextHeads start p u hl model index ctrl
  obtain ⟨w,n,rest,out,g⟩ := allHeads fill h rows u hl d f (by simpa [Rope.Powf.DefaultControl,layerArgs] using ctrl)
  have save : KeptBytes m (Layers.saveLayer v m) [(word v 4+44,4)] := KeptBytes.store ..
  exact ⟨w,n,(pre.trans rest).mono (by omega),out,⟨a,k,pre,h,g⟩,save.trans (f.trans g)⟩

end ProvableZdr.Llama2c.Compute.Forward.Heads
