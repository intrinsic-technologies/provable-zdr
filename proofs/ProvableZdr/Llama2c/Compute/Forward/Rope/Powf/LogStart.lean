import ProvableZdr.Llama2c.Compute.Forward.Rope.Powf.Machine

namespace ProvableZdr.Llama2c.Compute.Forward.Rope.Powf
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.powf
open Prelude.Execution.CallingConvention (mxcsrControlBits)
set_option maxRecDepth 18000
set_option maxHeartbeats 2000000

theorem logStart (m : KernelData) (coeff : Coefficients m) (v : Regs) (ctrl : DefaultControl v) (mx : MxcsrMasked v) :
    ∃ w, StepsLe Img.image (counts 2).length (atBlock 2 (b2 Img.place_powf) v m) (atBlock 3 (b3 Img.place_powf) w m) ∧
      Keep v w ∧ state3 w = prepareLog (state2 v) := by
  have r1 := coeff 0x4137b8 8 (by decide) (by decide)
  have r2 := coeff 0x413aa0 8 (by decide) (by decide)
  have mask : (Value.get 32 v[39]).extractLsb' 7 6 = 63 := mx
  obtain ⟨w,step,keep,regs⟩ : ∃ w, (atBlock 2 (b2 Img.place_powf) v m).blockStep Img.image =
      .next (atBlock 3 (b3 Img.place_powf) w m) ∧ Keep v w ∧ state3 w = prepareLog (state2 v) := by
    unfold atBlock
    rw [Thread.blockStep_enter lookup,b2_eval,link0,link1,link2]
    extract_lets fp₁ fp₂ fp₃ fp₄ fp₅ fp₆
    simp only [r1.1,r2.1,mask,↓reduceIte,Thread.transfer_jump_local,Thread.enter_of_func lookup]
    refine ⟨?_,?move,?_,?_⟩
    case move => rfl
    · scalar_keep_regs v
    · have x1 := defaultWiden ctrl (Value.get 128 v[26]) ((Value.get 128 v[26]).setWidth 32)
      have x4 := defaultInt (mx := fp₃) ((mxcsrControlBits_mxOr ..).trans ctrl) 0
        (((Value.get 64 v[0]-1060306944).setWidth 32 &&& 4286578688).sshiftRight 23)
      change State3.mk _ _ _ _ (movsLoadSpec 64 (memLoad m 0x413aa0 64)) _ fp₁ fp₄
          (movsLoadSpec 64 (memLoad m 0x4137b8 64)) = _
      have a : memLoad m 0x4137b8 64 = rom 0x4137b8 64 := r1.2
      have b : memLoad m 0x413aa0 64 = rom 0x413aa0 64 := r2.2
      rw [a,b,show fp₁ = _ from x1,show fp₄ = _ from x4]
      rfl
  exact ⟨w,StepsLe.blockAt lookup step (by decide),keep,regs⟩

end ProvableZdr.Llama2c.Compute.Forward.Rope.Powf
