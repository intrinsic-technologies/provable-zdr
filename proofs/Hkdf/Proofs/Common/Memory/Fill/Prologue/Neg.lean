import Hkdf.Proofs.Common.Memory.Copy.RegisterOps.Neg

set_option autoImplicit false

namespace Hkdf.Proofs.Common.Memory.Fill

open X86 X86.Machine X86.UserProcess X86.Helpers X86Proofs

theorem neg_ecx_step [Bindings] (s : RamState) (h : ReadyToStep s)
    (hcode : BytesAt s s.RIP [0xf7, 0xd9]) (hlow : s.RIP.toNat + 2 ≤ 2^32) :
    X86.Machine.step s = some (.next (afterStep s 2 fun t =>
      writeOutputs t (.reg 1 : Operand 32)
        (-((Operand.reg 1 : Operand 32).read t),
          (subSpec 0 ((Operand.reg 1 : Operand 32).read t)).2) 0 (BitVec.add s.RIP 2#64))) := by
  have result (x : BitVec 32) : negSpec x = (-x, (subSpec 0 x).2) :=
    Prod.ext rfl (Crypto.Compat.neg_flags x)
  have step := X86Proofs.neg_r32_step s h 0xd9 rfl rfl hcode hlow
  change X86.Machine.step s = some (.next (afterStep s 2 fun t =>
    writeOutputs t (.reg 1 : Operand 32) (negSpec ((Operand.reg 1 : Operand 32).read t)) 0
      (BitVec.add s.RIP 2#64))) at step
  simpa only [result] using step

def negEcxEffect (p : BitVec 64) (s : RamState) : Effect :=
  let a := (Operand.reg 1 : Operand 32).read s
  { rip := p + 2
    writes := [⟨(Operand.reg 1 : Operand 64), (-a).setWidth 64⟩]
    flags := some (.ofStatusFlags (subSpec 0 a).2) }

theorem neg_ecx_effect_step [Bindings] (p : BitVec 64) :
    StepEffect (fun s => s.RIP = p) (codeRange p [0xf7, 0xd9])
      (negEcxEffect p) := by
  rintro s h hcode rfl
  refine ⟨_, neg_ecx_step s h hcode.bytesAt (hcode.low (by simp) (by simp)),
    ReadyToStep.afterStep_writeOutputs h 2 _ _ 0 _,
    ⟨afterStep_writeOutputs_rip h 2 _ _ 0 _, ?_, StatusFlagsOutcome.allows_store ?_ _,
      AgreesExcept.afterStep_writeOutputs s 2 _ _ 0 _⟩⟩
  · show Operand.read _ _ = _
    rw [Operand.read_afterStep]
    simp only [Operand.read_writeOutputs_self32, Operand.read_afterFetches,
      Operand.read_beforeFetch]
  · exact StatusFlagsOutcome.allows_ofStatusFlags _

end Hkdf.Proofs.Common.Memory.Fill
