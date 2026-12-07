import LinuxUserProofs.Instructions.Hlt
import LinuxUserProofs.Instructions.Syscall
import X86Proofs.Core.Gpr

namespace ProvableZdr.Gate.Proof.EngineCpu

open LinuxUser LinuxUserProofs X86 X86.Helpers X86.Runtime X86Proofs
open LinuxUserProofs.SpecMRun LinuxUserProofs.Platform

/-- The generated instruction reports a processor exception in the input state. -/
def FaultsAt (action : SpecM Exception KernelState Unit) (s : KernelState) : Prop :=
  ∃ info : Exception_Info, action.run s = (.error (.raised (↑info : Exception)), s)

private def udInfo : Exception_Info := { vector := UD_Exception, linear_address := 0, error_code := 0 }

private theorem vm86 : (Execution_Mode.IA32e_Mode == .Virtual_8086_Mode) = false := rfl
private theorem realMode : (Execution_Mode.IA32e_Mode != .Real_Address_Mode) = true := rfl
private theorem nonzero : ((3 : Int) != 0) = true := rfl

section
variable [X86.Machine.Bindings]
variable (s : KernelState) (ip : Bits 64) (ctx : Instruction_Context)
variable (cpl : s.CPL = 3) (mode : Current_Mode.run s = (.ok .IA32e_Mode, s))

include mode cpl

/-- Legacy MSR instructions reject either invalid prefix and otherwise raise #GP at CPL 3. -/
theorem wrmsr_fault : FaultsAt (Instructions.WRMSR ip ctx) s := by
  refine ⟨if ctx.rex2_prefix_present || ctx.lock_prefix_present then udInfo else Hlt.gpInfo, ?_⟩
  unfold Instructions.WRMSR
  cases rex : ctx.rex2_prefix_present <;> cases lock : ctx.lock_prefix_present <;>
    simp only [run_bind, Fetch.run_get, mode, vm86, cpl, nonzero, realMode,
      Bool.not_false, Bool.not_true, Bool.false_eq_true, Bool.true_and, ite_false, ite_true] <;> rfl

theorem rdmsr_fault : FaultsAt (Instructions.RDMSR ip ctx) s := by
  refine ⟨if ctx.rex2_prefix_present || ctx.lock_prefix_present then udInfo else Hlt.gpInfo, ?_⟩
  unfold Instructions.RDMSR
  cases rex : ctx.rex2_prefix_present <;> cases lock : ctx.lock_prefix_present <;>
    simp only [run_bind, Fetch.run_get, mode, vm86, cpl, nonzero, realMode,
      Bool.not_false, Bool.not_true, Bool.false_eq_true, Bool.true_and, ite_false, ite_true] <;> rfl

end

end ProvableZdr.Gate.Proof.EngineCpu
