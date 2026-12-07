import ProvableZdr.Llama2c.Compute.Forward.Rope.Powf.Machine

namespace ProvableZdr.Llama2c.Compute.Forward.Rope.Powf
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.powf
open Prelude.Execution.CallingConvention (mxcsrControlBits)
set_option maxRecDepth 18000
set_option maxHeartbeats 2400000

theorem finishLog (m : KernelData) (coeff : Coefficients m) (v : Regs) (ctrl : DefaultControl v) (mx : MxcsrMasked v)
    (small : (logResult (state4 v)).2 = false)
    : ∃ w, StepsLe Img.image (counts 4).length (atBlock 4 (b4 Img.place_powf) v m) (atBlock 5 (b5 Img.place_powf) w m) ∧
      Keep v w ∧ state5 w = (logResult (state4 v)).1 := by
  have c4 := coeff 0x413a88 8 (by decide) (by decide)
  have c5 := coeff 0x413a90 8 (by decide) (by decide)
  have c6 := coeff 0x413a98 8 (by decide) (by decide)
  have c4v : memLoad m 0x413a88 64 = rom 0x413a88 64 := c4.2
  have c5v : memLoad m 0x413a90 64 = rom 0x413a90 64 := c5.2
  have c6v : memLoad m 0x413a98 64 = rom 0x413a98 64 := c6.2
  have mask : (Value.get 32 v[39]).extractLsb' 7 6 = 63 := mx
  obtain ⟨w,step,keep,regs⟩ : ∃ w, (atBlock 4 (b4 Img.place_powf) v m).blockStep Img.image = .next (atBlock 5 (b5 Img.place_powf) w m) ∧ Keep v w ∧ state5 w = (logResult (state4 v)).1 := by
    unfold atBlock
    rw [Thread.blockStep_enter lookup,b4_eval,link4,link5,link6]
    extract_lets fp₁ fp₂ fp₃ fp₄ fp₅ fp₆ fp₇ fp₈ fp₉ fp₁₀ fp₁₁ fp₁₂ fp₁₃ fp₁₄ fp₁₅ fp₁₆ fp₁₇ fp₁₈ fp₁₉ fp₂₀ fp₂₁ fp₂₂ fp₂₃ fp₂₄ fp₂₅ fp₂₆ fp₂₇
    have c2mx : Default fp₂ := (mxcsrControlBits_mxOr ..).trans ctrl
    let y₃ := mulsSpec 64 0x1f80 (Value.get 128 v[23]) (BitVec.setWidth 64 (Value.get 128 v[25]))
    have e3 : fp₃ = y₃ := by
      dsimp only [fp₃,y₃]
      rw [defaultMul ctrl]
    have c5mx : Default fp₅ := (mxcsrControlBits_mxOr ..).trans c2mx
    have c7mx : Default fp₇ := (mxcsrControlBits_mxOr ..).trans c5mx
    let y₈ := addsSpec 64 0x1f80 y₃ (rom 0x413a88 64)
    have e8 : fp₈ = y₈ := by
      dsimp only [fp₈,y₈]
      rw [defaultAdd c2mx,c4v,e3]
    have c10mx : Default fp₁₀ := (mxcsrControlBits_mxOr ..).trans c7mx
    let y₁₁ := mulsSpec 64 0x1f80 (Value.get 128 v[25]) (rom 0x413a90 64)
    have e11 : fp₁₁ = y₁₁ := by
      dsimp only [fp₁₁,y₁₁]
      rw [defaultMul c5mx,c5v]
    have c13mx : Default fp₁₃ := (mxcsrControlBits_mxOr ..).trans c10mx
    let y₁₄ := addsSpec 64 0x1f80 (movsLoadSpec 64 (rom 0x413a98 64)) (BitVec.setWidth 64 y₁₁)
    have e14 : fp₁₄ = y₁₄ := by
      dsimp only [fp₁₄,y₁₄]
      rw [defaultAdd c10mx,c6v,e11]
    have c16mx : Default fp₁₆ := (mxcsrControlBits_mxOr ..).trans c13mx
    let y₁₇ := mulsSpec 64 0x1f80 y₁₄ (BitVec.setWidth 64 (Value.get 128 v[29]))
    have e17 : fp₁₇ = y₁₇ := by
      dsimp only [fp₁₇,y₁₇]
      rw [defaultMul c13mx,e14]
    have c19mx : Default fp₁₉ := (mxcsrControlBits_mxOr ..).trans c16mx
    let y₂₀ := addsSpec 64 0x1f80 y₁₇ (BitVec.setWidth 64 (Value.get 128 v[27]))
    have e20 : fp₂₀ = y₂₀ := by
      dsimp only [fp₂₀,y₂₀]
      rw [defaultAdd c16mx,e17]
    let y₂₁ := mulsSpec 64 0x1f80 y₈ (BitVec.setWidth 64 (Value.get 128 v[24]))
    have e21 : fp₂₁ = y₂₁ := by
      dsimp only [fp₂₁,y₂₁]
      rw [defaultMul c7mx,e8]
    have c23mx : Default fp₂₃ := (mxcsrControlBits_mxOr ..).trans c19mx
    let y₂₄ := addsSpec 64 0x1f80 y₂₀ (BitVec.setWidth 64 y₂₁)
    have e24 : fp₂₄ = y₂₄ := by
      dsimp only [fp₂₄,y₂₄]
      rw [defaultAdd c19mx,e20,e21]
    let y₂₅ := mulsSpec 64 0x1f80 y₂₄ (BitVec.setWidth 64 (Value.get 128 v[26]))
    have e25 : fp₂₅ = y₂₅ := by
      dsimp only [fp₂₅,y₂₅]
      rw [defaultMul c23mx,e24]
    have c27mx : Default fp₂₇ := (mxcsrControlBits_mxOr ..).trans c23mx
    have branch : (!( (cmpSpec (BitVec.setWidth 16 (movdSpec 64 64 fp₂₅ >>> 47)) 32958).CF ||
        (cmpSpec (BitVec.setWidth 16 (movdSpec 64 64 fp₂₅ >>> 47)) 32958).ZF)) = false := by
      rw [e25]; exact small
    simp only [c4.1,c5.1,c6.1,mask,↓reduceIte,branch,Bool.false_eq_true,↓reduceIte,Thread.transfer_jump_local,Thread.enter_of_func lookup]
    refine ⟨?_,?move,?_,?_⟩
    case move => rfl
    · scalar_keep_regs v
    · change State5.mk _ fp₂₅ _ = _
      rw [e25]
      rfl
  exact ⟨w,StepsLe.blockAt lookup step (by decide),keep,regs⟩

end ProvableZdr.Llama2c.Compute.Forward.Rope.Powf
