import ProvableZdr.Llama2c.Compute.Forward.Rope.Powf.Machine

namespace ProvableZdr.Llama2c.Compute.Forward.Rope.Powf
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.powf
open Prelude.Execution.CallingConvention (mxcsrControlBits)
set_option maxRecDepth 18000
set_option maxHeartbeats 2400000

theorem startExp (m : KernelData) (coeff : Coefficients m) (v : Regs) (ctrl : DefaultControl v) (mx : MxcsrMasked v)
    : ∃ w, StepsLe Img.image (counts 5).length (atBlock 5 (b5 Img.place_powf) v m) (atBlock 6 (b6 Img.place_powf) w m) ∧
      Keep v w ∧ state6 w = prepareExp (state5 v) := by
  have c7 := coeff 0x414800 8 (by decide) (by decide)
  have c9 := coeff 0x414818 8 (by decide) (by decide)
  have c10 := coeff 0x414808 8 (by decide) (by decide)
  have c7v : memLoad m 0x414800 64 = rom 0x414800 64 := c7.2
  have c9v : memLoad m 0x414818 64 = rom 0x414818 64 := c9.2
  have c10v : memLoad m 0x414808 64 = rom 0x414808 64 := c10.2
  have mask : (Value.get 32 v[39]).extractLsb' 7 6 = 63 := mx
  obtain ⟨w,step,keep,regs⟩ : ∃ w, (atBlock 5 (b5 Img.place_powf) v m).blockStep Img.image = .next (atBlock 6 (b6 Img.place_powf) w m) ∧ Keep v w ∧ state6 w = prepareExp (state5 v) := by
    unfold atBlock
    rw [Thread.blockStep_enter lookup,b5_eval,link7,link8,link9,link10]
    extract_lets fp₁ fp₂ fp₃ fp₄ fp₅ fp₆ fp₇ fp₈ fp₉
    have c2mx : Default fp₂ := (mxcsrControlBits_mxOr ..).trans ctrl
    let y₃ := addsSpec 64 0x1f80 (Value.get 128 v[24]) (BitVec.setWidth 64 (movsLoadSpec 64 (rom 0x414800 64)))
    have e3 : fp₃ = y₃ := by
      dsimp only [fp₃,y₃]
      rw [defaultAdd ctrl,c7v]
    have c5mx : Default fp₅ := (mxcsrControlBits_mxOr ..).trans c2mx
    let y₆ := subsSpec 64 0x1f80 y₃ (BitVec.setWidth 64 (movsLoadSpec 64 (rom 0x414800 64)))
    have e6 : fp₆ = y₆ := by
      dsimp only [fp₆,y₆]
      rw [defaultSub c2mx,c7v,e3]
    let y₇ := subsSpec 64 0x1f80 (Value.get 128 v[24]) (BitVec.setWidth 64 y₆)
    have e7 : fp₇ = y₇ := by
      dsimp only [fp₇,y₇]
      rw [defaultSub c5mx,e6]
    have c9mx : Default fp₉ := (mxcsrControlBits_mxOr ..).trans c5mx
    simp only [c7.1,c9.1,c10.1,mask,↓reduceIte,Thread.transfer_jump_local,Thread.enter_of_func lookup]
    refine ⟨?_,?move,?_,?_⟩
    case move => rfl
    · scalar_keep_regs v
    · change State6.mk ((movdSpec 64 64 fp₃ + Value.get 64 v[7]) <<< 47) (BitVec.setWidth 64 (BitVec.setWidth 32 (movdSpec 64 64 fp₃) &&& 31)) _ (movsLoadSpec 64 (memLoad m 0x414808 64)) fp₇ (movsLoadSpec 64 (memLoad m 0x414818 64)) _ = _
      rw [c9v,c10v,e3,e7]
      rfl
  exact ⟨w,StepsLe.blockAt lookup step (by decide),keep,regs⟩

end ProvableZdr.Llama2c.Compute.Forward.Rope.Powf
