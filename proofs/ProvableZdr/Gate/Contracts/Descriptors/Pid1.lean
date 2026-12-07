import ProvableZdr.Gate.Contracts.Reply.ForwardDescriptor
import ProvableZdr.Gate.Proof.Control

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUserPrelude
open LinuxUser.Syscalls
open ProvableZdr.Gate.Contracts.Reply

/-- A concrete PID-1 descriptor slot and its target. -/
def Pid1Descriptor (s : KernelState) (number : DescriptorNumber)
    (target : OpenTarget) : Prop :=
  ∃ file, descriptorFile? s pid1 number = some file ∧ file.target = target

/-- A slot may be absent while the corresponding part of the gate has not been
created yet, or after the gate closes it. When present, its target is fixed. -/
def Pid1OptionalDescriptor (s : KernelState) (number : DescriptorNumber)
    (kind : OpenTarget → Prop) : Prop :=
  (descriptorFile? s pid1 number).isNone = true ∨
    ∃ file, descriptorFile? s pid1 number = some file ∧ kind file.target

def Pid1PipeSlot (s : KernelState) (number : DescriptorNumber) : Prop :=
  Pid1OptionalDescriptor s number (fun target => ∃ pipe, target = .pipe pipe)

def Pid1SocketSlot (s : KernelState) (number : DescriptorNumber) : Prop :=
  Pid1OptionalDescriptor s number (fun target => ∃ socket, target = .socket socket)

def Pid1NsmSlot (s : KernelState) : Prop :=
  Pid1OptionalDescriptor s 0 (fun target =>
    target = .file 6 ∨ target = .driver (.nsm 2))

/-- Slot 2 is occupied by the model file until that file is closed, then by a
pipe end after launch reuses its descriptor number. It can be empty during the
handoff between those phases. -/
def Pid1ModelOrPipeSlot (s : KernelState) : Prop :=
  Pid1OptionalDescriptor s 2
    (fun target => target = .file 7 ∨ ∃ pipe, target = .pipe pipe)

/-- The descriptor-table part of the forward machine invariant. The marker and
NSM use slot 0, the heartbeat and session socket use slot 1, and the model
file uses slot 2 until it is closed. The three pipe pairs then reuse slot 2
and occupy slots 3 through 7. The remaining descriptor numbers are free. -/
def Pid1FdsSlots (s : KernelState) : Prop :=
  Pid1NsmSlot s ∧
  Pid1SocketSlot s 1 ∧
  Pid1ModelOrPipeSlot s ∧
  Pid1PipeSlot s 3 ∧
  Pid1PipeSlot s 4 ∧ Pid1PipeSlot s 5 ∧
  Pid1PipeSlot s 6 ∧ Pid1PipeSlot s 7 ∧
  ∀ number, 8 ≤ number → descriptorFile? s pid1 number = none

/-- The target class forced by the descriptor number at a PID-1 write site.
The final conjunct prevents a write through any descriptor outside the two
socket slots from being classified as a socket write. -/
def Pid1WriteTargetAt (number : DescriptorNumber) (target : OpenTarget) : Prop :=
  (number = 1 → ∃ socket, target = .socket socket) ∧
  (number = 2 → (target = .file 7 ∨ ∃ pipe, target = .pipe pipe)) ∧
  (3 ≤ number ∧ number ≤ 7 → ∃ pipe, target = .pipe pipe) ∧
  (number ≠ 1 → ∀ socket, target ≠ .socket socket)

def Pid1PendingWrite (s : KernelState) (entry : SyscallEntry)
    (number : DescriptorNumber) : Prop :=
  ∃ task, s.external.task? pid1 = some task ∧ task.phase = .syscall entry ∧
    Engine.syscallNumber entry.context = 1 ∧
    ((Engine.syscallArguments entry.context).arg1.setWidth 32).toNat = number

/-- Every blocked scalar write, including the VSOCK credit wait, retains its
open-file description in the wait's first reference. -/
def Pid1BlockedWrite (s : KernelState) (entry : SyscallEntry) : Prop :=
  ∃ task wait ofd, s.external.task? pid1 = some task ∧
    task.phase = .blocked entry wait ∧
    Engine.syscallNumber entry.context = 1 ∧
    wait.references.head? = some ofd

/-- The state-local view of a pending or blocked PID-1 write. The descriptor
number of a pending write is tied to its actual saved syscall argument. -/
def Pid1OutstandingWrite (s : KernelState) : Prop :=
  (∀ entry number, Pid1PendingWrite s entry number →
    ∃ ofd target, WriteFdView s entry number ofd target ∧
      Pid1WriteTargetAt number target) ∧
  (∀ entry, Pid1BlockedWrite s entry →
    ∃ ofd target, WriteFdView s entry
      ((Engine.syscallArguments entry.context).arg1.setWidth 32).toNat ofd target ∧
      Pid1WriteTargetAt
        ((Engine.syscallArguments entry.context).arg1.setWidth 32).toNat target)

/-- The descriptor witness needed by the NSM ioctl bridge. The implication is
indexed by the saved syscall's unsigned arg1 and is vacuous unless PID 1 is
the selected task with a pending raw ioctl. -/
def Pid1NsmIoctlCore (s : KernelState) (number : DescriptorNumber) : Prop :=
  ∀ call : KernelData.PendingSyscall s.external pid1,
    Engine.syscallNumber call.entry.context = 16 →
    ((Engine.syscallArguments call.entry.context).arg1.setWidth 32).toNat = number →
    ∃ table, s.external.currentFileTable? = some table ∧
      ∃ fd : Files.DescriptorContext s.external table,
        fd.descriptor = number ∧
        fd.openFile.target = .driver (.nsm 2) ∧
        fd.openFile.hasFlag Files.OpenFlags.O_PATH = false

/-- A blocked session read or write keeps its open description reachable from a
descriptor table.  This is state-local so the wire contracts can consume it
without depending on the descriptor-field implementation. -/
def Pid1DescriptorRetains (s : KernelState) (file : OpenFileId) : Prop :=
  ∃ id table fd desc, s.external.fileTable? id = some table ∧
    table.descriptors.get? fd = some desc ∧ desc.openFileId = file

def Pid1BlockedSessionDescriptor (s : KernelState) : Prop :=
  ∀ {task entry it}, s.external.task? pid1 = some task →
    (task.phase = .blocked entry (.socket (.vsock (.receive it))) ∨
      task.phase = .blocked entry (.socket (.vsock (.send it)))) →
    Pid1DescriptorRetains s it.file

/-- The NSM descriptor witness and the blocked-session descriptor witness. -/
def Pid1NsmIoctl (s : KernelState) (number : DescriptorNumber) : Prop :=
  Pid1NsmIoctlCore s number ∧ Pid1BlockedSessionDescriptor s

/-- At the measured fork call PID 1 keeps the input pipe's read end in slot 2
and the output pipe's write end in slot 5. Their access modes are the low two
status bits of the corresponding open-file descriptions. -/
def ForkPipeStatuses (s : KernelState) : Prop :=
  Control.selected s →
    s.RIP = 0x400214 →
    s.regValue .rax = 57 →
    ∃ input output inputPipe outputPipe,
      descriptorFile? s pid1 2 = some input ∧
      descriptorFile? s pid1 5 = some output ∧
      input.target = .pipe inputPipe ∧ input.status = 0 ∧
      output.target = .pipe outputPipe ∧ output.status = 1

/-- The complete descriptor field. NSM is conditional on a pending ioctl, so
boot and parked states do not need to expose an NSM descriptor. -/
def Pid1Fds (s : KernelState) : Prop :=
  Pid1FdsSlots s ∧ Pid1OutstandingWrite s ∧
    (∀ number, Pid1NsmIoctl s number) ∧ ForkPipeStatuses s

theorem Pid1Fds.nsmIoctl {s : KernelState} (fds : Pid1Fds s)
    {number : DescriptorNumber} : Pid1NsmIoctl s number :=
  fds.2.2.1 number

theorem Pid1Fds.blockedSession {s : KernelState} (fds : Pid1Fds s) :
    Pid1BlockedSessionDescriptor s :=
  (fds.nsmIoctl (number := 0)).2

theorem Pid1Fds.writePending {s : KernelState} (fds : Pid1Fds s)
    {entry number} (pending : Pid1PendingWrite s entry number) :
    ∃ ofd target, WriteFdView s entry number ofd target ∧
      Pid1WriteTargetAt number target :=
  fds.2.1.1 entry number pending

theorem Pid1Fds.writeBlocked {s : KernelState} (fds : Pid1Fds s)
    {entry} (blocked : Pid1BlockedWrite s entry) :
    ∃ ofd target, WriteFdView s entry
      ((Engine.syscallArguments entry.context).arg1.setWidth 32).toNat ofd target ∧
      Pid1WriteTargetAt
        ((Engine.syscallArguments entry.context).arg1.setWidth 32).toNat target :=
  fds.2.1.2 entry blocked

end ProvableZdr.Gate.Proof
