import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.Pipe2Site
import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.ModelSiteComplete
import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.Boot
import ProvableZdr.Gate.Proof.Machine.Extra
import ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.SiteFacts
import ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Sites
import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.ForkWords
import ProvableZdr.Gate.Proof.Sub.Pid1Table.RunAgreement
import ProvableZdr.Gate.Proof.Sub.Kept.SlotLooseFinalSrc
import ProvableZdr.Gate.Proof.Pid1Prov.OutputSpill

/-! # The descriptor site facts from the source facts of the history induction

`siteFacts` supplies `SiteFacts h s` to the step cases of the `fds` field
(`Machine/Pid1Cases.lean`) at `MachineInv.step_local` and at `ZdrInstance.fdsStep`. Its five
fields are the five leaves that were stated in `Pid1Cases`, moved here so that the source facts
(`SourceFacts h s`: the machine invariant and the carried facts at `s` and at every earlier
source) are in scope. Each has the conclusion of the old leaf and its hypotheses on the pending
call or on the edge.

The route to closing them: `ledgerAt` gives the agreement of PID 1's table with its ledger
(`Ledger.lean`), `Sites.lean` gives each conclusion from the ledger contents at the site, and the
ledger contents at a site follow from the descriptor calls PID 1 completed before reaching it. -/

namespace ProvableZdr.Gate.Proof.Sub.Pid1OpenSites
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs
open LinuxUser.Syscalls

private theorem sourceAgreement : Sub.Pid1FdSources.SourceAgreement :=
  fun before facts => Sub.Pid1Table.ledgerAgrees_of_history before facts.prefixMachine

/-- At the saved return from the socket wrapper the NSM device is PID 1's only descriptor: both
callers have opened it, and at the second caller the heartbeat close has released its socket. -/
theorem socketWrapperOnlyNsm_of_source {h s w} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (call : KernelData.PendingSyscall s.external pid1)
    (ret : call.entry.returnPoint.rip = 0x4001dc) :
    ∃ fd, Pid1Descriptor s fd (.driver (.nsm 2)) ∧ ∀ n, n ≠ fd → Pid1SlotFree s n :=
  Sub.Pid1FdSources.socketWrapperOnlyNsm_of_agreement sourceAgreement
    inv src call ret

/-- PID 1 issues `pipe2` with slots 0 and 1 held and two of slots 2 to 7 free. -/
theorem pid1Pipe2Site_of_source {h s w} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (call : KernelData.PendingSyscall s.external pid1)
    (number : Engine.syscallNumber call.entry.context = 293) :
    Pid1SlotHeld s 0 ∧ Pid1SlotHeld s 1 ∧
      ∃ a b : Nat, 2 ≤ a ∧ a < b ∧ b ≤ 7 ∧ Pid1SlotFree s a ∧ Pid1SlotFree s b :=
  Sub.Pid1FdSources.pid1Pipe2Site_of_agreement sourceAgreement
    inv src call number

/-- An `open` of PID 1 whose flags are not the model file's is the marker or the NSM device, issued
with slot 0 free. -/
theorem pid1BootOpenSite_of_source {h s w} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (call : KernelData.PendingSyscall s.external pid1)
    (number : Engine.syscallNumber call.entry.context = 2)
    (boot : (Engine.syscallArguments call.entry.context).arg2.toNat ∉ [0x800c1, 0x80201]) :
    Pid1SlotFree s 0 ∧
      (memory s pid1 (Engine.syscallArguments call.entry.context).arg1.toNat 10 =
          some ("/.zdr-eif".toUTF8.push 0) ∨
        memory s pid1 (Engine.syscallArguments call.entry.context).arg1.toNat 9 =
          some ("/dev/nsm".toUTF8.push 0)) :=
  Sub.Pid1FdSources.pid1BootOpenSite_of_agreement sourceAgreement
    inv src call number boot

/-- An `open` of PID 1 with the model file's flags is of `/m`, issued either with slots 0 and 1 held
and slot 2 free, or on the early cleanup path with `0x80201` while inode 7 is absent. -/
theorem pid1ModelOpenSite_of_source {h s w} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (call : KernelData.PendingSyscall s.external pid1)
    (number : Engine.syscallNumber call.entry.context = 2)
    (model : (Engine.syscallArguments call.entry.context).arg2.toNat ∈ [0x800c1, 0x80201]) :
    ((Pid1SlotHeld s 0 ∧ Pid1SlotHeld s 1 ∧ Pid1SlotFree s 2) ∨
        ((Engine.syscallArguments call.entry.context).arg2.toNat = 0x80201 ∧
          s.external.fileSystem.metadata.get? 7 = none)) ∧
      memory s pid1 (Engine.syscallArguments call.entry.context).arg1.toNat 3 =
        some ("/m".toUTF8.push 0) :=
  Sub.Pid1FdSources.ModelOpen.pid1ModelOpenSite_of_agreement_bss sourceAgreement
    (Sub.Kept.SlotLoose.bssFdSlotsStep_of_spill_src Pid1Prov.outputSpill) inv src call number model

set_option linter.unusedVariables false in
/-- When a schedule or an instruction first exposes the fork call, PID 1's table still holds the
input pipe's reader in slot 2 and the output pipe's writer in slot 5 with their original access
modes. -/
theorem forkArrivalDescriptors_of_source {h s w d u es} (inv : Invariant installed h s w)
    (src : SourceFacts h s)
    (turn : (∃ tid, d = .schedule tid) ∨ (∃ inputs, d = .run inputs))
    (step : Engine.step P s d = .next u es)
    (arrives : ¬ (Control.selected s ∧ s.RIP = 0x400214 ∧ s.regValue .rax = 57))
    (selected : Control.selected u) (pc : u.RIP = 0x400214) (nr : u.regValue .rax = 57) :
    Pid1Cases.ForkDescriptors s :=
  Sub.Pid1FdSources.forkArrivalDescriptors_of_agreement
    sourceAgreement
    (Sub.Kept.SlotLoose.bssFdSlotsStep_of_spill_src Pid1Prov.outputSpill) inv src step selected pc

/-- The descriptor site facts at a state of the history induction. -/
theorem siteFacts {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s) :
    SiteFacts h s where
  socketWrapper := socketWrapperOnlyNsm_of_source inv src
  pipe2 := pid1Pipe2Site_of_source inv src
  bootOpen := pid1BootOpenSite_of_source inv src
  modelOpen := pid1ModelOpenSite_of_source inv src
  forkArrival := forkArrivalDescriptors_of_source inv src

end ProvableZdr.Gate.Proof.Sub.Pid1OpenSites
