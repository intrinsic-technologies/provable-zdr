import ProvableZdr.Gate.Proof.Sub.ChildExecPath.ParentRows
import ProvableZdr.Gate.Proof.Pid1Prov.MmapArguments

namespace ProvableZdr.Gate.Proof.Sub.ChildExecPath
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls LinuxUser.Syscalls.Memory KernelFrame

/-- The gate probes an address above the user range. All accepted replies
to the measured mmap leave the kernel unchanged. -/
theorem parent_mmap_handler {h s w answers r} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (call : KernelData.PendingSyscall s.external pid1) (nr : Engine.syscallNumber call.entry.context = 9)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) :
    ParentMemory s.external r.kernel := by
  have args := Pid1Prov.mmapArguments_at_reply inv src.machine src.extra.transfers src.prefixMachine call nr
  rw [nr] at ran
  suffices same : r.kernel = s.external by rw [same]; exact .refl _
  apply Walk.dispatch_noKvm (R := fun k => k = s.external) (fun eq => eq ▸ src.machine.pid1.noKvm)
    (handler := Handler.returning fun a => Mmap.execute (.decode a)) rfl _ ran
  intro last out body
  obtain ⟨_,raw,_⟩ := Walk.returning_run body
  change (Mmap.execute (Mmap.Arguments.decode (Engine.syscallArguments call.entry.context))).run _ = _ at raw
  rw [args] at raw
  exact gate_mmap_body raw

end ProvableZdr.Gate.Proof.Sub.ChildExecPath
