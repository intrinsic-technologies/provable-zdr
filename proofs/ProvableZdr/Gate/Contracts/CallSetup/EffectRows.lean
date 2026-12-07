import ProvableZdr.Gate.Contracts.CallSetup.EffectSite

namespace ProvableZdr.Gate.Proof.CallSetup
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86Proofs X86.UserProcess

def GateEffectSite.ofModels (pc : BitVec 64) (bytes : List UInt8) (loc : Control.Location)
    {pre : KernelState → Prop} {effect : KernelState → X86Proofs.Effect}
    (step : ∀ t p, StepEffectAt t p pre (codeRange pc bytes) effect)
    (exactModel : ∀ t p, StepExactAt t p pre (codeRange pc bytes) effect)
    (placed : Control.locate pc = some loc) (text : ∀ x ∈ codeRange pc bytes, x ∈ Img.code)
    (short : bytes.length < 2^32) (free : refusalFree bytes = true)
    (range : 0x400000 ≤ pc.toNat ∧ pc.toNat < 0x407000 ∧ pc.toNat ∉ ReleasePC.repeatString)
    (guard : ∀ s, Control.guards pc s loc.body → pre s)
    (emits : ∀ s, writesAt pc s loc.body = (effect s).writes) : GateEffectSite :=
  ⟨pc,bytes,effect,pre,loc,placed,text,short,free,range,guard,emits,step,exactModel⟩

macro "lifted_pre " h:term "," depth:num : term => do
  let mut g := h
  for _ in [:depth.getNat] do g ← `(($g).2)
  `((($g).1 rfl).1)

macro "phase_effect " pc:num "," bytes:term "," len:num "," blk:num "," idx:num "," body:term "," depth:num "," step:term "," exactModel:term : term =>
  `(GateEffectSite.ofModels $pc $bytes
      ⟨⟨Img.Fn.f_4011a0.fn,Img.place_f_4011a0⟩,$blk,$idx,($body Img.place_f_4011a0)⟩
      $step $exactModel (by kernel_rfl)
      (by apply Lift.codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
            (by simp [Img.sections]) ($pc - 0x400000) $len <;> decide +kernel)
      (by decide) (by decide +kernel) (by decide +kernel)
      (by intro s g; exact lifted_pre g,$depth) (by intro s; rfl))

end ProvableZdr.Gate.Proof.CallSetup
