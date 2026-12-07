import ProvableZdr.Llama2c.Musl.Libm.Scratch
import ProvableZdr.Llama2c.Img.Fn.chat

namespace ProvableZdr.Llama2c.Compute.Greedy
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs.VM
open Img.Fn.chat

inductive Site where
  | initial | subsequent

inductive Phase where
  | temperature | ordered | init | alignment | scan | finish

def Site.index (s : Site) (v : Regs) : BitVec 64 :=
  match s with
  | .initial => word v 15
  | .subsequent => word v 1

def Site.label (s : Site) (p : Phase) : Nat :=
  (match s with | .initial => 14 | .subsequent => 37) +
  (match p with | .temperature => 0 | .ordered => 1 | .init => 2 | .alignment => 3 | .scan => 4 | .finish => 5)

noncomputable def Site.body (s : Site) (p : Phase) (π : Placement) : Body KernelData :=
  match s, p with
  | .initial, .temperature => b14 π | .subsequent, .temperature => b37 π
  | .initial, .ordered => b15 π | .subsequent, .ordered => b38 π
  | .initial, .init => b16 π | .subsequent, .init => b39 π
  | .initial, .alignment => b17 π | .subsequent, .alignment => b40 π
  | .initial, .scan => b18 π | .subsequent, .scan => b41 π
  | .initial, .finish => b19 π | .subsequent, .finish => b42 π

noncomputable def Site.atPhase (s : Site) (p : Phase) (π : Placement) (v : Regs) (m : KernelData) :
    Thread KernelData := ⟨"chat", s.label p, 0, ⟨v, s.body p π, m⟩, []⟩

/-- The live chat frame across sampling, including the checkpoint position and sampler address. -/
structure Frame (v w : Regs) : Prop where
  bx : w[3] = v[3]
  sp : w[4] = v[4]
  bp : w[5] = v[5]
  r12 : w[12] = v[12]
  r13 : w[13] = v[13]
  r14 : w[14] = v[14]
  controls : savedControls w = savedControls v

theorem Frame.trans {u v w} (a : Frame u v) (b : Frame v w) : Frame u w :=
  ⟨b.bx.trans a.bx, b.sp.trans a.sp, b.bp.trans a.bp, b.r12.trans a.r12, b.r13.trans a.r13,
   b.r14.trans a.r14, b.controls.trans a.controls⟩

/-- The second copy of the scan writes ECX and keeps the previous token in R15. -/
structure SiteFrame (s : Site) (v w : Regs) : Prop extends Frame v w where
  previous : s=.subsequent → w[15]=v[15]

theorem SiteFrame.trans {s u v w} (a : SiteFrame s u v) (b : SiteFrame s v w) : SiteFrame s u w :=
  ⟨a.toFrame.trans b.toFrame,fun h => (b.previous h).trans (a.previous h)⟩

end ProvableZdr.Llama2c.Compute.Greedy
