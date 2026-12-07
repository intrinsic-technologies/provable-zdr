import ProvableZdr.Gate.Proof.Machine.Pid1ForkDescriptors
import ProvableZdr.Gate.Proof.Machine.Pid1Slots

/-! # The program-position facts of PID 1's descriptor sites

`SiteFacts h s` holds the five facts `Machine/Pid1Cases.lean` needs about PID 1's descriptor table
at its own call sites: the socket wrapper, `pipe2`, the two kinds of `open`, and the first arrival
at the fork call. Each field is the conclusion of the leaf of the same name in `Pid1Cases`, under
that leaf's hypotheses on the pending call or on the edge.

They are facts about the whole execution up to `s`, so their proofs need the source facts of the
history induction (`SourceFacts h s`), which `Pid1Cases` cannot import. The step cases of the `fds`
field take `SiteFacts h s` as a hypothesis, and `Sub.Pid1OpenSites.siteFacts` supplies it where the
source facts are in scope. -/

namespace ProvableZdr.Gate.Proof.Sub.Pid1OpenSites
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs
open LinuxUser.Syscalls

/-- PID 1's descriptor table at its descriptor call sites, at the state `s` the history `h`
reaches. -/
structure SiteFacts (h : List Edge) (s : KernelState) : Prop where
  /-- `Pid1Cases.socketWrapperOnlyNsm`: at the saved return from the socket wrapper the NSM
  device is PID 1's only descriptor. -/
  socketWrapper : ∀ call : KernelData.PendingSyscall s.external pid1,
    call.entry.returnPoint.rip = 0x4001dc →
    ∃ fd, Pid1Descriptor s fd (.driver (.nsm 2)) ∧ ∀ n, n ≠ fd → Pid1SlotFree s n
  /-- `Pid1Cases.pid1Pipe2Site`: PID 1 issues `pipe2` with slots 0 and 1 held and two of slots 2
  to 7 free. -/
  pipe2 : ∀ call : KernelData.PendingSyscall s.external pid1,
    Engine.syscallNumber call.entry.context = 293 →
    Pid1SlotHeld s 0 ∧ Pid1SlotHeld s 1 ∧
      ∃ a b : Nat, 2 ≤ a ∧ a < b ∧ b ≤ 7 ∧ Pid1SlotFree s a ∧ Pid1SlotFree s b
  /-- `Pid1Cases.pid1BootOpenSite`: an `open` of PID 1 whose flags are not the model file's is
  the marker or the NSM device, issued with slot 0 free. -/
  bootOpen : ∀ call : KernelData.PendingSyscall s.external pid1,
    Engine.syscallNumber call.entry.context = 2 →
    (Engine.syscallArguments call.entry.context).arg2.toNat ∉ [0x800c1, 0x80201] →
    Pid1SlotFree s 0 ∧
      (memory s pid1 (Engine.syscallArguments call.entry.context).arg1.toNat 10 =
          some ("/.zdr-eif".toUTF8.push 0) ∨
        memory s pid1 (Engine.syscallArguments call.entry.context).arg1.toNat 9 =
          some ("/dev/nsm".toUTF8.push 0))
  /-- `Pid1Cases.pid1ModelOpenSite`: an `open` of PID 1 with the model file's flags is of `/m`,
  issued with slots 0 and 1 held and slot 2 free, or on the early cleanup path while inode 7 is
  absent. -/
  modelOpen : ∀ call : KernelData.PendingSyscall s.external pid1,
    Engine.syscallNumber call.entry.context = 2 →
    (Engine.syscallArguments call.entry.context).arg2.toNat ∈ [0x800c1, 0x80201] →
    ((Pid1SlotHeld s 0 ∧ Pid1SlotHeld s 1 ∧ Pid1SlotFree s 2) ∨
        ((Engine.syscallArguments call.entry.context).arg2.toNat = 0x80201 ∧
          s.external.fileSystem.metadata.get? 7 = none)) ∧
      memory s pid1 (Engine.syscallArguments call.entry.context).arg1.toNat 3 =
        some ("/m".toUTF8.push 0)
  /-- `Pid1Cases.forkArrivalDescriptors`: when a schedule or an instruction first exposes the
  fork call, PID 1 holds the input pipe's reader in slot 2 and the output pipe's writer in
  slot 5. -/
  forkArrival : ∀ {d : Decision} {u : KernelState} {es : List Event},
    ((∃ tid, d = .schedule tid) ∨ (∃ inputs, d = .run inputs)) →
    Engine.step P s d = .next u es →
    ¬ (Control.selected s ∧ s.RIP = 0x400214 ∧ s.regValue .rax = 57) →
    Control.selected u → u.RIP = 0x400214 → u.regValue .rax = 57 →
    Pid1Cases.ForkDescriptors s

end ProvableZdr.Gate.Proof.Sub.Pid1OpenSites
