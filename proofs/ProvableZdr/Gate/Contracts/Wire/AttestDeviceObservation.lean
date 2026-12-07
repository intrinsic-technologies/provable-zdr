import ProvableZdr.Gate.Contracts.Wire.AttestDispatch
import ProvableZdr.Gate.Contracts.Wire.AttestIoctlCopies
import ProvableZdr.Gate.Contracts.Wire.AttestIoctlRefresh

namespace ProvableZdr.Gate.Contracts.Wire
open Spec Spec.Gate Proof LinuxUser LinuxUser.Syscalls LinuxUserProofs

/-- Connect the descriptor in the current file table to the driver append.
Linux may refresh rseq on return to PID 1. The observer still sees the one
request logged by the driver. -/
theorem attest_device_submission {h s w u events answers request backing value table}
    {c : KernelData.PendingSyscall s.external pid1} (inv : Invariant installed h s w)
    (pending : s.external.pendingSyscall? pid1 = some c)
    (number : Engine.syscallNumber c.entry.context = 16)
    (command : (Engine.syscallArguments c.entry.context).arg2.setWidth 32 = 0xc0200a00)
    (address : (Engine.syscallArguments c.entry.context).arg3 = 0x447a50)
    (fd : Files.DescriptorContext s.external table) (lookup : s.external.currentFileTable? = some table)
    (descriptor : fd.descriptor = ((Engine.syscallArguments c.entry.context).arg1.setWidth 32).toNat)
    (device : fd.openFile.target = .driver (.nsm 2)) (opened : fd.openFile.hasFlag Files.OpenFlags.O_PATH = false)
    (driver : (Nsm.ioctl Nsm.NSM_IOCTL_RAW 0x447a50).run ⟨s.external,answers,[],some [],Engine.cpuInfo P⟩ =
      .ok (value,⟨{s.external with drivers.nsmRequests := s.external.drivers.nsmRequests.push request,backing := backing},
        [],[],some [],Engine.cpuInfo P⟩))
    (step : Engine.step P s (.reply answers) = .next u events) :
    u.external.drivers.nsmRequests = s.external.drivers.nsmRequests.push request ∧
      (installed.nsm.observe ⟨s,.reply answers,u,events⟩).1 = [octets request] := by
  let k := {s.external with drivers.nsmRequests := s.external.drivers.nsmRequests.push request,backing := backing}
  have present : s.external.currentTask?.isSome = true := by
    simpa only [KernelData.currentTask?,c.selected,Option.bind_some] using c.present
  have ran := attestation_dispatch (final := k) fd lookup descriptor device opened command (address ▸ driver)
    (by exact ⟨inv.endpoint.noKvm.files,inv.endpoint.noKvm.vms⟩) present
  have logged := (ioctl_reply_refresh pending (inv.endpoint.pid1Process.seccomp c) (number ▸ ran) rfl
    (fun _ found => inv.endpoint.pid1Quiet.not_pending found) step).1
  exact ⟨logged,GateCase.submitted_request (e := ⟨s,.reply answers,u,events⟩) logged⟩

end ProvableZdr.Gate.Contracts.Wire
