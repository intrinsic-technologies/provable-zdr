import ProvableZdr.Llama2c.Compute.Forward.Heads.Advance

namespace ProvableZdr.Llama2c.Compute.Forward.Heads.Layer
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.forward
open Scores (atBlock)
private noncomputable abbrev img := Img.image
private noncomputable abbrev π := Img.place_forward

def costPerHead (cost pos : Nat) := 296+cost+10*pos+1226*(pos+1)+17*((pos+1)/4)
def writesFrom (v : Regs) (m : KernelData) (pos : Nat) : Nat → Nat → List Range
  | 0, _ => []
  | more+1, h => stepWrites v m h pos ++ writesFrom v m pos more (h+1)

structure Exit (v w : Regs) (m : KernelData) (pos : Nat) : Prop where
  count : word w 0=32
  model : word w 7=Scores.model v m
  savedModel : word w 15=Scores.model v m
  scoresEnd : word w 13=WeightedSum.cursor (Scores.headRow v m 31) 4 (pos+1)
  output : word w 1=output v m 31

/-- Execute all 32 attention heads of one layer, including every key score,
    expf, normalized score, memset, value accumulation and counter update.
    The exit counter is 32 and the output cursor has advanced 4,096 floats. -/
theorem run {cost : Nat} (fill : SatisfiesWithin img "memset" (WeightedSum.Clear.spec img.code) (fun _ => cost))
    {v m pos} (p : Input img.code π Img.place_expf v m pos) :
    ∃ w n, StepsLe img (32*costPerHead cost pos) (atBlock 46 (b46 π) v m) (atBlock 98 (b98 π) w n) ∧
      State v w m n 32 ∧ Exit v w m pos ∧ KeptBytes m n (writesFrom v m pos 32 0) := by
  have loop (left h : Nat) (positive : 0<left) (total : h+left=32) (u : Regs) (k : KernelData) (s : State v u m k h) :
      ∃ w n, StepsLe img (left*costPerHead cost pos) (atBlock 46 (b46 π) u k) (atBlock 98 (b98 π) w n) ∧
        State v w m n 32 ∧ Exit v w m pos ∧ KeptBytes k n (writesFrom v m pos left h) := by
    induction left generalizing h u k with
    | zero => omega
    | succ n ih =>
      have hr : h<32 := by omega
      obtain ⟨ready,counter⟩ := entry p s hr
      obtain ⟨a,t,work,regs,count,frame⟩ := Head.counted fill ready counter
      have next := advance p s hr ready regs count frame
      have ptr := s.pointers
      rw [ptr.writes,s.sp] at frame
      change KeptBytes k t (stepWrites v m h pos) at frame
      cases n with
      | zero =>
        have last : h=31 := by omega
        subst h
        rw [ite_eq_right (by decide : ¬31<31)] at work
        refine ⟨a,t,by simpa [costPerHead] using work,next,?_,by simpa [writesFrom] using frame⟩
        exact ⟨regs.count,regs.model.trans ptr.model,regs.savedModel.trans ptr.model,by rw [regs.scoresEnd,ptr.score],
          regs.output.trans ptr.output⟩
      | succ n =>
        rw [ite_eq_left (by omega : h<31)] at work
        obtain ⟨w,n',tail,done_,exit_,f⟩ := ih (h+1) (by omega) (by omega) a t next
        refine ⟨w,n',?_,done_,exit_,frame.trans f⟩
        apply (work.trans tail).mono
        change costPerHead cost pos+(n+1)*costPerHead cost pos≤(n+1+1)*costPerHead cost pos
        rw [Nat.succ_mul (n+1)]; omega
  exact loop 32 0 (by decide) rfl v m (initial p)

end ProvableZdr.Llama2c.Compute.Forward.Heads.Layer
