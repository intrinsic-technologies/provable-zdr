import ProvableZdr.Gate.Contracts.Wire.AttestDeviceCut
import ProvableZdr.Gate.Contracts.Wire.AttestMeasuredReply

namespace ProvableZdr.Gate.Contracts.Wire
open Spec Spec.Gate Proof LinuxUser LinuxUser.Syscalls

/-- The issuing descriptor resolves to the open NSM device when PID 1
has a pending raw NSM ioctl. -/
def AttestNsmDescriptorAt (s : KernelState) : Prop :=
  ∀ c : KernelData.PendingSyscall s.external pid1, s.external.pendingSyscall? pid1 = some c →
    Engine.syscallNumber c.entry.context = 16 → (Engine.syscallArguments c.entry.context).arg2.setWidth 32 = 0xc0200a00 →
    ∃ table, s.external.currentFileTable? = some table ∧ ∃ fd : Files.DescriptorContext s.external table,
      fd.descriptor = ((Engine.syscallArguments c.entry.context).arg1.setWidth 32).toNat ∧
      fd.openFile.target = .driver (.nsm 2) ∧ fd.openFile.hasFlag Files.OpenFlags.O_PATH = false

/-- The NSM descriptor slots of a single state, in the shape of
`Pid1NsmIoctl`: every pending PID-1 raw ioctl names an open NSM driver
descriptor in the current file table. -/
def AttestNsmIoctlSlots (s : KernelState) : Prop :=
  ∀ number, ∀ call : KernelData.PendingSyscall s.external pid1,
    Engine.syscallNumber call.entry.context = 16 →
    ((Engine.syscallArguments call.entry.context).arg1.setWidth 32).toNat = number →
    ∃ table, s.external.currentFileTable? = some table ∧
      ∃ fd : Files.DescriptorContext s.external table,
        fd.descriptor = number ∧ fd.openFile.target = .driver (.nsm 2) ∧
        fd.openFile.hasFlag Files.OpenFlags.O_PATH = false

theorem attest_nsm_descriptor_of_slots {s : KernelState} («slots» : AttestNsmIoctlSlots s) :
    AttestNsmDescriptorAt s :=
  fun c _ nr _ => «slots» _ c nr rfl

end ProvableZdr.Gate.Contracts.Wire
