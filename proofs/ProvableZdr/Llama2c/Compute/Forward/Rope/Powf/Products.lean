import ProvableZdr.Llama2c.Compute.Forward.Rope.Powf.Machine

namespace ProvableZdr.Llama2c.Compute.Forward.Rope.Powf
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.powf
open Prelude.Execution.CallingConvention (mxcsrControlBits)
set_option maxRecDepth 18000
set_option maxHeartbeats 2400000

theorem products (m : KernelData) (coeff : Coefficients m) (v : Regs) (ctrl : DefaultControl v) (mx : MxcsrMasked v)
    (t0 : Readable m (Value.get 64 v[1] <<< 4 + Value.get 64 v[6]) 8 ∧ memLoad m (Value.get 64 v[1] <<< 4 + Value.get 64 v[6]) 64 = rom (Value.get 64 v[1] <<< 4 + Value.get 64 v[6]) 64)
    (t1 : Readable m (Value.get 64 v[1] <<< 4 + Value.get 64 v[6] + 8) 8 ∧ memLoad m (Value.get 64 v[1] <<< 4 + Value.get 64 v[6] + 8) 64 = rom (Value.get 64 v[1] <<< 4 + Value.get 64 v[6] + 8) 64)
    : ∃ w, StepsLe Img.image (counts 3).length (atBlock 3 (b3 Img.place_powf) v m) (atBlock 4 (b4 Img.place_powf) w m) ∧
      Keep v w ∧ state4 w = logProducts (state3 v) := by
  have c3 := coeff 0x413a80 8 (by decide) (by decide)
  have c3v : memLoad m 0x413a80 64 = rom 0x413a80 64 := c3.2
  have t0v : memLoad m (Value.get 64 v[1] <<< 4 + Value.get 64 v[6]) 64 = rom (Value.get 64 v[1] <<< 4 + Value.get 64 v[6]) 64 := t0.2
  have t1v : memLoad m (Value.get 64 v[1] <<< 4 + Value.get 64 v[6] + 8) 64 = rom (Value.get 64 v[1] <<< 4 + Value.get 64 v[6] + 8) 64 := t1.2
  have mask : (Value.get 32 v[39]).extractLsb' 7 6 = 63 := mx
  obtain ⟨w,step,keep,regs⟩ : ∃ w, (atBlock 3 (b3 Img.place_powf) v m).blockStep Img.image = .next (atBlock 4 (b4 Img.place_powf) w m) ∧ Keep v w ∧ state4 w = logProducts (state3 v) := by
    unfold atBlock
    rw [Thread.blockStep_enter lookup,b3_eval,link3]
    extract_lets fp₁ fp₂ fp₃ fp₄ fp₅ fp₆ fp₇ fp₈ fp₉ fp₁₀ fp₁₁ fp₁₂ fp₁₃ fp₁₄ fp₁₅ fp₁₆ fp₁₇ fp₁₈ fp₁₉ fp₂₀ fp₂₁ fp₂₂ fp₂₃ fp₂₄
    have c2mx : Default fp₂ := (mxcsrControlBits_mxOr ..).trans ctrl
    let y₃ := cvtss2sdSpec 0x1f80 (Value.get 128 v[25]) (BitVec.setWidth 32 (movdSpec 32 128 (BitVec.setWidth 32 (Value.get 64 v[0]))))
    have e3 : fp₃ = y₃ := by
      dsimp only [fp₃,y₃]
      rw [defaultWiden ctrl]
    have c5mx : Default fp₅ := (mxcsrControlBits_mxOr ..).trans c2mx
    have c7mx : Default fp₇ := (mxcsrControlBits_mxOr ..).trans c5mx
    let y₈ := mulsSpec 64 0x1f80 y₃ (rom (Value.get 64 v[1] <<< 4 + Value.get 64 v[6]) 64)
    have e8 : fp₈ = y₈ := by
      dsimp only [fp₈,y₈]
      rw [defaultMul c2mx,t0v,e3]
    have c10mx : Default fp₁₀ := (mxcsrControlBits_mxOr ..).trans c7mx
    let y₁₁ := subsSpec 64 0x1f80 y₈ (BitVec.setWidth 64 (Value.get 128 v[28]))
    have e11 : fp₁₁ = y₁₁ := by
      dsimp only [fp₁₁,y₁₁]
      rw [defaultSub c7mx,e8]
    have c13mx : Default fp₁₃ := (mxcsrControlBits_mxOr ..).trans c10mx
    have c15mx : Default fp₁₅ := (mxcsrControlBits_mxOr ..).trans c13mx
    let y₁₆ := addsSpec 64 0x1f80 (Value.get 128 v[27]) (rom (Value.get 64 v[1] <<< 4 + Value.get 64 v[6] + 8) 64)
    have e16 : fp₁₆ = y₁₆ := by
      dsimp only [fp₁₆,y₁₆]
      rw [defaultAdd c5mx,t1v]
    let y₁₇ := mulsSpec 64 0x1f80 (Value.get 128 v[23]) (BitVec.setWidth 64 y₁₁)
    have e17 : fp₁₇ = y₁₇ := by
      dsimp only [fp₁₇,y₁₇]
      rw [defaultMul c10mx,e11]
    have c19mx : Default fp₁₉ := (mxcsrControlBits_mxOr ..).trans c15mx
    let y₂₀ := mulsSpec 64 0x1f80 y₁₁ (BitVec.setWidth 64 y₁₁)
    have e20 : fp₂₀ = y₂₀ := by
      dsimp only [fp₂₀,y₂₀]
      rw [defaultMul c13mx,e11]
    let y₂₁ := mulsSpec 64 0x1f80 y₂₀ (BitVec.setWidth 64 y₂₀)
    have e21 : fp₂₁ = y₂₁ := by
      dsimp only [fp₂₁,y₂₁]
      rw [defaultMul c19mx,e20]
    let y₂₂ := addsSpec 64 0x1f80 y₁₆ (BitVec.setWidth 64 y₁₇)
    have e22 : fp₂₂ = y₂₂ := by
      dsimp only [fp₂₂,y₂₂]
      rw [defaultAdd c15mx,e16,e17]
    have c24mx : Default fp₂₄ := (mxcsrControlBits_mxOr ..).trans c19mx
    simp only [c3.1,t0.1,t1.1,mask,↓reduceIte,Thread.transfer_jump_local,Thread.enter_of_func lookup]
    refine ⟨?_,?move,?_,?_⟩
    case move => rfl
    · scalar_keep_regs v
    · change State4.mk _ (movsLoadSpec 64 (memLoad m 0x413a80 64)) fp₂₁ fp₁₁ _ fp₂₂ _ fp₂₀ = _
      rw [c3v,e21,e11,e22,e20]
      rfl
  exact ⟨w,StepsLe.blockAt lookup step (by decide),keep,regs⟩

end ProvableZdr.Llama2c.Compute.Forward.Rope.Powf
