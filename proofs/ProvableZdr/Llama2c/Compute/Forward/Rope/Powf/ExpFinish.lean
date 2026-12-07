import ProvableZdr.Llama2c.Compute.Forward.Rope.Powf.Machine

namespace ProvableZdr.Llama2c.Compute.Forward.Rope.Powf
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.powf
open Prelude.Execution.CallingConvention (mxcsrControlBits)
set_option maxRecDepth 18000
set_option maxHeartbeats 2400000

theorem finishExp (m : KernelData) (coeff : Coefficients m) (v : Regs) (ctrl : DefaultControl v) (mx : MxcsrMasked v)
    (t0 : Readable m (Value.get 64 v[2] + Value.get 64 v[1] <<< 3) 8 ∧ memLoad m (Value.get 64 v[2] + Value.get 64 v[1] <<< 3) 64 = rom (Value.get 64 v[2] + Value.get 64 v[1] <<< 3) 64)
    (ret : Readable m (Value.get 64 v[4]) 8 ∧ (memLoad m (Value.get 64 v[4]) 64).toNat < Memory.userLimit) :
    ∃ o, ExecWithin Img.image (counts 6).length (atBlock 6 (b6 Img.place_powf) v m) o ∧
      (Call.mk v m).Returns o ∧ o.store = m ∧ Value.get 128 o.values[23] = result (state6 v) := by
  have c11 := coeff 0x414810 8 (by decide) (by decide)
  have c11v : memLoad m 0x414810 64 = rom 0x414810 64 := c11.2
  have t0v : memLoad m (Value.get 64 v[2] + Value.get 64 v[1] <<< 3) 64 = rom (Value.get 64 v[2] + Value.get 64 v[1] <<< 3) 64 := t0.2
  have mask : (Value.get 32 v[39]).extractLsb' 7 6 = 63 := mx
  obtain ⟨o,step,abi,kept,regs⟩ : ∃ o, (atBlock 6 (b6 Img.place_powf) v m).blockStep Img.image = .done o ∧ (Call.mk v m).Returns o ∧ o.store = m ∧ Value.get 128 o.values[23] = result (state6 v) := by
    unfold atBlock
    rw [Thread.blockStep_enter lookup,b6_eval,link11]
    extract_lets fp₁ fp₂ fp₃ fp₄ fp₅ fp₆ fp₇ fp₈ fp₉ fp₁₀ fp₁₁ fp₁₂ fp₁₃ fp₁₄ fp₁₅ fp₁₆ fp₁₇ fp₁₈ fp₁₉ fp₂₀ fp₂₁ fp₂₂ fp₂₃ fp₂₄ fp₂₅ fp₂₆ fp₂₇
    have c2mx : Default fp₂ := (mxcsrControlBits_mxOr ..).trans ctrl
    have c4mx : Default fp₄ := (mxcsrControlBits_mxOr ..).trans c2mx
    have c6mx : Default fp₆ := (mxcsrControlBits_mxOr ..).trans c4mx
    let y₇ := mulsSpec 64 0x1f80 (Value.get 128 v[23]) (BitVec.setWidth 64 (Value.get 128 v[24]))
    have e7 : fp₇ = y₇ := by
      dsimp only [fp₇,y₇]
      rw [defaultMul c2mx]
    have c9mx : Default fp₉ := (mxcsrControlBits_mxOr ..).trans c6mx
    let y₁₀ := mulsSpec 64 0x1f80 (Value.get 128 v[25]) (BitVec.setWidth 64 (Value.get 128 v[24]))
    have e10 : fp₁₀ = y₁₀ := by
      dsimp only [fp₁₀,y₁₀]
      rw [defaultMul ctrl]
    have c12mx : Default fp₁₂ := (mxcsrControlBits_mxOr ..).trans c9mx
    let y₁₃ := addsSpec 64 0x1f80 y₇ (rom 0x414810 64)
    have e13 : fp₁₃ = y₁₃ := by
      dsimp only [fp₁₃,y₁₃]
      rw [defaultAdd c6mx,c11v,e7]
    let y₁₄ := mulsSpec 64 0x1f80 (Value.get 128 v[24]) (BitVec.setWidth 64 (Value.get 128 v[24]))
    have e14 : fp₁₄ = y₁₄ := by
      dsimp only [fp₁₄,y₁₄]
      rw [defaultMul c4mx]
    have c16mx : Default fp₁₆ := (mxcsrControlBits_mxOr ..).trans c12mx
    let y₁₇ := mulsSpec 64 0x1f80 y₁₃ (BitVec.setWidth 64 y₁₄)
    have e17 : fp₁₇ = y₁₇ := by
      dsimp only [fp₁₇,y₁₇]
      rw [defaultMul c12mx,e13,e14]
    let y₁₈ := addsSpec 64 0x1f80 y₁₀ (BitVec.setWidth 64 (Value.get 128 v[28]))
    have e18 : fp₁₈ = y₁₈ := by
      dsimp only [fp₁₈,y₁₈]
      rw [defaultAdd c9mx,e10]
    have c20mx : Default fp₂₀ := (mxcsrControlBits_mxOr ..).trans c16mx
    let y₂₁ := addsSpec 64 0x1f80 y₁₇ (BitVec.setWidth 64 y₁₈)
    have e21 : fp₂₁ = y₂₁ := by
      dsimp only [fp₂₁,y₂₁]
      rw [defaultAdd c16mx,e17,e18]
    have c23mx : Default fp₂₃ := (mxcsrControlBits_mxOr ..).trans c20mx
    let y₂₄ := mulsSpec 64 0x1f80 y₂₁ (BitVec.setWidth 64 (movdSpec 64 128 (Value.get 64 v[0] + rom (Value.get 64 v[2] + Value.get 64 v[1] <<< 3) 64)))
    have e24 : fp₂₄ = y₂₄ := by
      dsimp only [fp₂₄,y₂₄]
      rw [defaultMul c20mx,t0v,e21]
    let y₂₅ := cvtsd2ssSpec 0x1f80 y₂₄ (BitVec.setWidth 64 y₂₄)
    have e25 : fp₂₅ = y₂₅ := by
      dsimp only [fp₂₅,y₂₅]
      rw [defaultNarrow c23mx,e24]
    have c27mx : Default fp₂₇ := (mxcsrControlBits_mxOr ..).trans c23mx
    simp only [c11.1,t0.1,mask,↓reduceIte,ret.1,ret.2,and_self,↓reduceIte,Thread.transfer_returned,Thread.ret_nil]
    refine ⟨?_,?move,?_,?_,?_⟩
    case move => rfl
    · exact (leaf_returns (c := ⟨v,m⟩) (o := _) (Keep.refl v) rfl rfl rfl rfl rfl rfl rfl rfl rfl (by scalar_controls v)).1
    · rfl
    · exact e25
  exact ⟨o,ExecWithin.doneAt lookup step (Nat.le_refl _),abi,kept,regs⟩

end ProvableZdr.Llama2c.Compute.Forward.Rope.Powf
