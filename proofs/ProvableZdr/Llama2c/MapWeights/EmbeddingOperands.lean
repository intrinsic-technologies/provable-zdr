import ProvableZdr.Llama2c.MapWeights.Embedding

namespace ProvableZdr.Llama2c.MapWeights.Embedding
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.memory_map_weights

/-- Register projection for the two indexed SSE instructions. Keeping the
    address and control projections separate avoids evaluating unused SSE results. -/
theorem mulControl (p : BitVec 64) (xs : Values Value 4) (m : KernelData) :
    (Reg.mxcsr.read (Op.state p (Reg.operands [.xmm 0,.mxcsr,.gpr 8,.gpr 0] []) xs m)).get 32=xs[1].get 32 := by
  have packed : xs=#v[xs[0],xs[1],xs[2],xs[3]] := by
    apply Vector.ext; intro i hi
    have cases : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
    rcases cases with rfl|rfl|rfl|rfl <;> rfl
  conv => lhs; rw [packed]
  simp (disch := decide) only [cfg_eval,↓ite_eq_left,↓ite_eq_right]

theorem mulAddress (p : BitVec 64) (xs : Values Value 4) (m : KernelData) :
    (AddrMode.sib 8 (some 0) 2 .none).addr (Op.state p (Reg.operands [.xmm 0,.mxcsr,.gpr 8,.gpr 0] []) xs m) (p+6)=
      xs[2].get 64+(xs[3].get 64 <<< 2) := by
  have packed : xs=#v[xs[0],xs[1],xs[2],xs[3]] := by
    apply Vector.ext; intro i hi
    have cases : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
    rcases cases with rfl|rfl|rfl|rfl <;> rfl
  conv => lhs; rw [packed]
  simp (disch := decide) only [cfg_eval,BitVec.reduceSetWidth,↓ite_eq_left,↓ite_eq_right]

theorem storeAddress (p : BitVec 64) (xs : Values Value 3) (m : KernelData) :
    (AddrMode.sib 7 (some 1) 2 .none).addr (Op.state p (Reg.operands [.xmm 0,.gpr 7,.gpr 1] []) xs m) (p+5)=
      xs[1].get 64+(xs[2].get 64 <<< 2) := by
  have packed : xs=#v[xs[0],xs[1],xs[2]] := by
    apply Vector.ext; intro i hi
    have cases : i=0 ∨ i=1 ∨ i=2 := by omega
    rcases cases with rfl|rfl|rfl <;> rfl
  conv => lhs; rw [packed]
  simp (disch := decide) only [cfg_eval,BitVec.reduceSetWidth,↓ite_eq_left,↓ite_eq_right]

/-- CVTSI2SS may raise sticky flags, leaving the exception mask unchanged. -/
theorem conversionMask (p : BitVec 64) (xs : Values Value 3) (m : KernelData)
    (ctrl : Prelude.Execution.CallingConvention.mxcsrControlBits (xs[2].get 32)=
      Prelude.Execution.CallingConvention.mxcsrControlBits 0x1f80) :
    let s := Op.state p (EffectPart.reads (.reg .mxcsr) [.xmm 0,.gpr 2,.mxcsr] []) xs m
    ((EffectPart.reg .mxcsr).value (cvtsi2ssXmmR32Effect p 4 0 2 s) s |>.get 32).extractLsb' 7 6=63 := by
  have packed : xs=#v[xs[0],xs[1],xs[2]] := by
    apply Vector.ext; intro i hi
    have cases : i=0 ∨ i=1 ∨ i=2 := by omega
    rcases cases with rfl|rfl|rfl <;> rfl
  dsimp only
  conv => lhs; rw [packed]
  simp (disch := decide) only [cfg_eval,↓ite_eq_left,↓ite_eq_right]
  exact Compute.Forward.Rope.maskedControl ctrl

end ProvableZdr.Llama2c.MapWeights.Embedding
