import ProvableZdr.Gate.Proof.Machine.Extra.IoFrames.OpenFileSystem
import ProvableZdr.Gate.Proof.Machine.Quiet.Handlers.OpenSN

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.IoFrames
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls

/-- A read-only open and the early PID-1 marker and device opens cannot enter
either mutating lookup branch, even after a stack-growth retry. -/
theorem open_unchanged_flags {k raw answers cpu r tid}
    (flags : raw.arg2 = 0x80000 ∨ raw.arg2 = 0x80002 ∨ raw.arg2 = Llama2c.openFlagsRO)
    (ran : Syscalls.execute k 2 raw answers cpu = .ok r) :
    FileSystemAway r.outcome tid raw k r.kernel := by
  have quiet : (Files.Open.Arguments.decode raw).toRequest.creates = false ∧
      (Files.Open.Arguments.decode raw).toRequest.flags &&& Files.OpenFlags.O_TRUNC = 0 := by
    rcases flags with h | h | h <;>
      simp only [Files.Open.Arguments.decode, Files.Open.Arguments.toRequest, h,
        Files.Open.Request.build, Files.Open.Request.creates] <;> decide
  apply openFileSystem_of_sites (tid := tid) _ ran
  intro grown growth rs
  constructor
  · intro path copied parent name md lookup
    exact nomatch quiet.1.symm.trans (Quiet.Handlers.creates_of_creatable lookup)
  · intro path copied file md lookup truncate
    simp [Files.Open.Request.truncates, quiet.2] at truncate

/-- Every non-PID-1 open is an engine read-only open. The pre-exec gate
child's saved syscall-number census excludes open. -/
theorem child_open_fileSystem {s : KernelState} {tid answers r}
    (mi : MachineInv s) (child : tid ≠ pid1) (call : KernelData.PendingSyscall s.external tid)
    (nr : Engine.syscallNumber call.entry.context = 2)
    (ran : Syscalls.execute s.external 2 (Engine.syscallArguments call.entry.context)
      answers (Engine.cpuInfo P) = .ok r) :
    FileSystemAway r.outcome tid (Engine.syscallArguments call.entry.context) s.external r.kernel :=
  open_unchanged_flags (.inr (.inr ((mi.childCalls.noWriteOpen tid child call).2.2.2.2.2 nr).2.1)) ran

end ProvableZdr.Gate.Proof.Extra.KernelStop.IoFrames
