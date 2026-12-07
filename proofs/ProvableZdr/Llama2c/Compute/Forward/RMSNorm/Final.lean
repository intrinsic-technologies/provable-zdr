import ProvableZdr.Llama2c.Compute.Forward.RMSNorm.Root.Final
import ProvableZdr.Llama2c.Compute.Forward.RMSNorm.ScalePhase
import ProvableZdr.Llama2c.Compute.Forward.Layers.Normalize

namespace ProvableZdr.Llama2c.Compute.Forward.RMSNorm.Final
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.forward
open Scores (atBlock)
set_option maxRecDepth 16000
set_option maxHeartbeats 800000

def weights (v : Regs) (m : KernelData) := memLoad m (word v 7+120) 64
def writes (sp x : BitVec 64) := Root.writes sp ++ [(x,16384)]

structure Space (v : Regs) (m : KernelData) : Prop where
  root : Root.Space m (word v 4)
  eps : Readable m Root.epsilon 4
  one : Readable m Root.fastOne 4
  weightField : Readable m (word v 7+120) 8
  weights : Readable m (Final.weights v m) 16384
  x : Readable m (word v 14) 16384
  dst : Writable Img.image.code m (word v 14) 16384
  apart : NumDisjoint (Final.weights v m,16384) (word v 14,16384)
  widthApart : Apart m (word v 4+92) 4 (word v 14) 16384

/-- From the final-layer exit, execute the sum of squares, the reciprocal
    square root on both machine paths and the in-place scale of all 4,096
    floats. The next block quantizes x for the classifier. -/
theorem normalize {v m} (p : Space v m) (bound : word v 9 = 4095) (mx : MxcsrMasked v) :
    ∃ w n, StepsLe Img.image 33889 (atBlock 188 (b188 Img.place_forward) v m)
        (atBlock 206 (b206 Img.place_forward) w n) ∧
      word w 4 = word v 4 ∧ word w 14 = word v 14 ∧ word w 3 = weights v m ∧
      word w 5 = 4096 ∧ word w 9 = 4095 ∧ savedControls w = savedControls v ∧
      KeptBytes m n (writes (word v 4) (word v 14)) := by
  obtain ⟨a,scan,wa,bpa,stack,xa,_,ba,ctrl⟩ := Layers.finalReduction Root.lookup p.weightField bound
    p.root.width p.root.dim p.x mx
  obtain ⟨b,k,sqrt,rb,frame⟩ := Root.reciprocal (stack.symm ▸ p.root) p.eps p.one (MxcsrMasked.of_saved ctrl mx) ba
  rw [stack] at frame
  have bx : word b 3 = weights v m := rb.regs.1.trans wa
  have x : word b 14 = word v 14 := rb.regs.2.2.2.2.1.trans xa
  have sp := rb.sp.trans stack
  have bbp := rb.regs.2.1.trans bpa
  have control := rb.regs.2.2.2.2.2.2.trans ctrl
  obtain ⟨c,pack,rc⟩ := Root.pack (bx.symm ▸ frame.readable p.weights) (x.symm ▸ frame.readable p.x)
    (by rw [bx,x]; exact p.apart) rb.bound
  have wc := rc.regs.1.trans bx
  have xc := rc.regs.2.2.2.2.1.trans x
  have sc := rc.sp.trans sp
  have cc := rc.regs.2.2.2.2.2.2.trans control
  have wd : memLoad k (word c 4+92) 32 = 4096 := by rw [sc]; exact (frame.load p.root.width.1 p.root.apart).trans p.root.dim
  obtain ⟨w,n,scale,endRegs,write⟩ := Scale.phase Root.lookup .finalNorm (v := c) (m := k)
    (by exact ⟨sc.symm ▸ frame.readable p.root.width,wd⟩) (by intro h; cases h)
    (xc.symm ▸ frame.readable p.x) (show Readable k (word c 3) 16384 from wc.symm ▸ frame.readable p.weights)
    (show Writable Img.image.code k (word c 14) 16384 from xc.symm ▸ frame.writable p.dst)
    (MxcsrMasked.of_saved cc mx) (by intro _; change Apart k (word c 4+92) 4 (word c 14) 16384
                                     rw [sc,xc]; exact Apart.of_space' frame.space p.widthApart)
  change KeptBytes k n [(word c 14,16384)] at write
  rw [xc] at write
  exact ⟨w,n,(((scan.trans sqrt).trans pack).trans scale).mono (by decide),
    (congrArg (Value.get 64) endRegs.kept.2.1).trans sc,(congrArg (Value.get 64) endRegs.kept.2.2.2.2.2.1).trans xc,
    (congrArg (Value.get 64) endRegs.kept.1).trans wc,(congrArg (Value.get 64) endRegs.kept.2.2.1).trans (rc.regs.2.1.trans bbp),
    (congrArg (Value.get 64) endRegs.r9).trans rc.bound,endRegs.kept.2.2.2.2.2.2.2.trans cc,frame.trans write⟩

end ProvableZdr.Llama2c.Compute.Forward.RMSNorm.Final
