import ProvableZdr.Gate.TraceProofs.Replay
import LinuxUserProofs.Instructions.Syscall

/-! Pair a user SYSCALL instruction across independent LinuxUser loader states. -/

namespace ProvableZdr.Gate.FrameProofs
open ProvableZdr.Spec ProvableZdr.Spec.Gate

open LinuxUser LinuxUser.Machine LinuxUserProofs

/-- Conditions on a selected user task at the SYSCALL instruction. -/
structure SyscallSite (s : KernelState) (tid : Tid) (t : Task) (i : StepInputs) : Prop where
  current : s.external.current = some tid
  task : s.external.task? tid = some t
  user : t.phase = .user
  space : (s.external.space? t.space).isSome = true
  ready : ReadyToStepAt i.tsc i.pageFaultPresent s
  lstar : s.IA32_LSTAR = syscallEntry
  sce : s.IA32_EFER.SCE = 1

/-- The syscall MSRs observed in a saved kernel-entry context. LSTAR and EFER.SCE
are separate premises of `SyscallSite`. -/
def syscallControls {σ : Type} (s : X86.State σ) : BitVec 64 × BitVec 64 :=
  (s.IA32_STAR, s.IA32_FMASK)

theorem syscallControls_fixed {s u : KernelState}
    (fixed : X86Proofs.fixedPart u = X86Proofs.fixedPart s) :
    syscallControls u = syscallControls s := by
  exact congrArg (@syscallControls Unit) fixed

end ProvableZdr.Gate.FrameProofs
