import ProvableZdr.Llama2c.Basic.Common
import LinuxUserProofs.VM.PendingCall

namespace ProvableZdr.Llama2c.Musl.Stdio.KernelStep
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM

/-- A returning syscall preserves the callee-saved register values and RSP. -/
theorem returned_keeps {v w : Regs} {result : BitVec 64} (h : ReturnedRegs v result w) : Keep v w := by
  have same (i : Nat) (hi : i < Reg.count) (safe : i ≠ 0 ∧ i ≠ 1 ∧ i ≠ 11) : w[i] = v[i] :=
    h.2 i hi safe.1 safe.2.1 safe.2.2
  refine ⟨same 3 (by decide) (by decide),same 4 (by decide) (by decide),same 5 (by decide) (by decide),
    same 12 (by decide) (by decide),same 13 (by decide) (by decide),same 14 (by decide) (by decide),
    same 15 (by decide) (by decide),?_⟩
  exact savedControls_of_eq (congrArg (Value.get 64) (same 53 (by decide) (by decide)))
    (congrArg (fun x : Value => Prelude.Execution.CallingConvention.mxcsrControlBits (x.get 32))
      (same 39 (by decide) (by decide)))

/-- A block-step observation at a certified one-instruction syscall site is
also its instruction-step observation. -/
theorem instruction {img : Image KernelData} {th : Thread KernelData} {f : Sym} {F : Func KernelData}
    {site cont : Nat} {regs : Regs} {m : KernelData} {s : List (Frame KernelData)}
    (sys : SysCall img f F site cont) (h : th.blockStep img = .kernel regs m (.block f site cont s)) :
    th.step img = .kernel regs m (.block f site cont s) := by
  cases known : img.func th.fn with
  | none => rw [Thread.blockStep_of_func_none known] at h; contradiction
  | some g =>
    rw [Thread.blockStep_of_func known] at h
    rcases Thread.transfer_eq_kernel h with ⟨_,eq⟩ | ⟨_,eq,_⟩
    · have fn : f = th.fn := (Resume.block.inj eq).1
      have label : site = th.label := (Resume.block.inj eq).2.1
      rw [←fn,sys.func] at known
      cases known
      rw [Thread.step_last (fn ▸ sys.func) (by rw [←label,sys.block.1]; omega)]
      exact h
    · contradiction

end ProvableZdr.Llama2c.Musl.Stdio.KernelStep
