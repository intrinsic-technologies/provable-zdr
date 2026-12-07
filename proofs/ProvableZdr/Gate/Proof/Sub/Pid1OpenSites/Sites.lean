import ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Paths
import ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.LedgerCalls

/-! # The five open-site leaves over the ledger at the site

Each statement of `Machine/Pid1Cases.lean` (`pid1BootOpenSite`, `pid1ModelOpenSite`,
`pid1Pipe2Site`, `socketWrapperOnlyNsm`, `forkArrivalDescriptors`) from

* the agreement of PID 1's table with a ledger (`ledgerAt` for `pid1FdLedger h`),
* the contents of that ledger at the site, and
* for the two `open` leaves, the PID-1 table at the issuing SYSCALL for the path.

What is left of each leaf is its hypothesis on the ledger: which slots the completed descriptor
calls of the history have left held and free when PID 1 reaches the site. -/

namespace ProvableZdr.Gate.Proof.Sub.Pid1OpenSites
open Spec Spec.Gate LinuxUser LinuxUserPrelude Census.Prov Pid1Prov
open ForkHistory

variable {ledger : Nat → Option OpenFile} {s : KernelState}

theorem Agrees.slotHeld (agrees : Agrees ledger s) {n : Nat}
    (slot : (ledger n).isSome = true) : Pid1SlotHeld s n := by
  obtain ⟨g, hg⟩ := Option.isSome_iff_exists.mp slot
  obtain ⟨f, hf, _, _⟩ := agrees.held n g hg
  exact Option.isSome_of_eq_some hf

/-- `Pid1Cases.socketWrapperOnlyNsm`: the ledger holds the NSM device in one slot and nothing
else. -/
theorem socketWrapperOnlyNsm_of_ledger (agrees : Agrees ledger s) {fd : Nat} {g : OpenFile}
    (slot : ledger fd = some g) (nsm : g.target = .driver (.nsm 2))
    (rest : ∀ n, n ≠ fd → ledger n = none) :
    ∃ fd, Pid1Descriptor s fd (.driver (.nsm 2)) ∧ ∀ n, n ≠ fd → Pid1SlotFree s n := by
  obtain ⟨f, hf, _, htg⟩ := agrees.held fd g slot
  have target : f.target = .driver (.nsm 2) :=
    (htg.eq ⟨by rw [nsm]; nofun, by rw [nsm]; nofun, by rw [nsm]; nofun⟩).trans nsm
  exact ⟨fd, ⟨f, hf, target⟩, fun n ne => agrees.free n (rest n ne)⟩

/-- `Pid1Cases.pid1Pipe2Site`: the ledger holds slots 0 and 1 and has two of slots 2 to 7
free. -/
theorem pid1Pipe2Site_of_ledger (agrees : Agrees ledger s)
    (zero : (ledger 0).isSome = true) (one : (ledger 1).isSome = true) {a b : Nat}
    (low : 2 ≤ a) (order : a < b) (high : b ≤ 7) (first : ledger a = none)
    (second : ledger b = none) :
    Pid1SlotHeld s 0 ∧ Pid1SlotHeld s 1 ∧
      ∃ a b : Nat, 2 ≤ a ∧ a < b ∧ b ≤ 7 ∧ Pid1SlotFree s a ∧ Pid1SlotFree s b :=
  ⟨agrees.slotHeld zero, agrees.slotHeld one, a, b, low, order, high, agrees.free a first,
    agrees.free b second⟩

/-- `Pid1Cases.forkArrivalDescriptors`: the ledger holds a pipe's read end in slot 2 and a
pipe's write end in slot 5. -/
theorem forkArrivalDescriptors_of_ledger (agrees : Agrees ledger s) {input output : OpenFile}
    {inputPipe outputPipe : PipeId}
    (two : ledger 2 = some input) (inputTarget : input.target = .pipe inputPipe)
    (inputStatus : input.status = 0)
    (five : ledger 5 = some output) (outputTarget : output.target = .pipe outputPipe)
    (outputStatus : output.status = 1) : Pid1Cases.ForkDescriptors s := by
  obtain ⟨i, hi, sti, tgi⟩ := agrees.held 2 input two
  obtain ⟨o, ho, sto, tgo⟩ := agrees.held 5 output five
  refine ⟨i, o, inputPipe, outputPipe, hi, ho, ?_, sti.trans inputStatus, ?_,
    sto.trans outputStatus⟩
  · exact (tgi.eq ⟨by rw [inputTarget]; nofun, by rw [inputTarget]; nofun,
      by rw [inputTarget]; nofun⟩).trans inputTarget
  · exact (tgo.eq ⟨by rw [outputTarget]; nofun, by rw [outputTarget]; nofun,
      by rw [outputTarget]; nofun⟩).trans outputTarget

/-- `Pid1Cases.pid1BootOpenSite`: the ledger has slot 0 free, and the path is the table's. -/
theorem pid1BootOpenSite_of_ledger {h : List Edge} {w : Cursor}
    (inv : Invariant installed h s w) (mi : MachineInv s)
    (call : KernelData.PendingSyscall s.external pid1)
    (number : Engine.syscallNumber call.entry.context = 2)
    (boot : (Engine.syscallArguments call.entry.context).arg2.toNat ∉ [0x800c1, 0x80201])
    (facts : HoldsAt gateTable h s (savedIssueContext call.entry))
    (agrees : Agrees ledger s) (zero : ledger 0 = none) :
    Pid1SlotFree s 0 ∧
      (memory s pid1 (Engine.syscallArguments call.entry.context).arg1.toNat 10 =
          some ("/.zdr-eif".toUTF8.push 0) ∨
        memory s pid1 (Engine.syscallArguments call.entry.context).arg1.toNat 9 =
          some ("/dev/nsm".toUTF8.push 0)) :=
  ⟨agrees.free 0 zero, pid1BootOpenPath_of_table inv mi call number boot facts⟩

/-- `Pid1Cases.pid1ModelOpenSite`: the ledger holds slots 0 and 1 and has slot 2 free, or the
open is the truncating one of a model file that is not there; the path is the table's. -/
theorem pid1ModelOpenSite_of_ledger {h : List Edge} {w : Cursor}
    (inv : Invariant installed h s w) (mi : MachineInv s)
    (call : KernelData.PendingSyscall s.external pid1)
    (number : Engine.syscallNumber call.entry.context = 2)
    (model : (Engine.syscallArguments call.entry.context).arg2.toNat ∈ [0x800c1, 0x80201])
    (facts : HoldsAt gateTable h s (savedIssueContext call.entry))
    (agrees : Agrees ledger s)
    («slots» : ((ledger 0).isSome = true ∧ (ledger 1).isSome = true ∧ ledger 2 = none) ∨
      ((Engine.syscallArguments call.entry.context).arg2.toNat = 0x80201 ∧
        s.external.fileSystem.metadata.get? 7 = none)) :
    ((Pid1SlotHeld s 0 ∧ Pid1SlotHeld s 1 ∧ Pid1SlotFree s 2) ∨
        ((Engine.syscallArguments call.entry.context).arg2.toNat = 0x80201 ∧
          s.external.fileSystem.metadata.get? 7 = none)) ∧
      memory s pid1 (Engine.syscallArguments call.entry.context).arg1.toNat 3 =
        some ("/m".toUTF8.push 0) := by
  refine ⟨?_, pid1ModelOpenPath_of_table inv mi call number model facts⟩
  rcases «slots» with ⟨zero, one, two⟩ | absent
  · exact .inl ⟨agrees.slotHeld zero, agrees.slotHeld one, agrees.free 2 two⟩
  · exact .inr absent

end ProvableZdr.Gate.Proof.Sub.Pid1OpenSites
