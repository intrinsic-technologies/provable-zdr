import ProvableZdr.Gate.Proof.Sub.Pid1Table.RunDescriptors
import ProvableZdr.Gate.Proof.Sub.Pid1Table.NsmLedger
import ProvableZdr.Gate.Proof.Sub.Kept.SlotCallsIssue

namespace ProvableZdr.Gate.Proof.Pid1Cases
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open Sub.Pid1OpenSites

/-- Ledger contents at the two issuing instructions. Both wrappers preserve the
incoming descriptor in RDI. Linux interprets its low 32 bits as the descriptor number. -/
structure RunIssueLedgerRows (h : List Edge) (s : KernelState) : Prop where
  write : Control.selected s → s.RIP = 0x40016e →
    (pid1FdLedger h ((s.regValue .rdi).setWidth 32).toNat).isSome = true
  ioctl : Control.selected s → s.RIP = 0x4000f6 →
    ∃ g, pid1FdLedger h ((s.regValue .rdi).setWidth 32).toNat = some g ∧
      g.target = .driver (.nsm 2)

private theorem issue_row {h s w u es inputs t entry} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (on : Control.selected s)
    (step : Engine.step P s (.run inputs) = .next u es)
    (hit : u.external.task? pid1 = some t) (phase : t.phase = .syscall entry) :
    (s.RIP.toNat, (Engine.syscallNumber entry.context).toNat) ∈ Coverage.syscallRows ∧
      (Engine.syscallArguments entry.context).arg1 = s.regValue .rdi := by
  rcases Census.pid1_run_row_or_syscall inv on step with unchanged | ⟨t', e', found, ph, issued⟩
  · have user := on.2
    rw [← unchanged.task, hit] at user
    simp [phase, Task.Phase.isUser] at user
  · obtain rfl := Option.some.inj (found.symm.trans hit)
    obtain rfl := Task.Phase.syscall.inj (ph.symm.trans phase)
    have row := (Pid1Prov.syscall_registers_of_table
      (Sub.Kept.SlotCalls.issueFacts src on issued.site) issued.site).1.row
    have number : Engine.syscallNumber e'.context = Engine.syscallNumber (Machine.ThreadContext.capture s) := by
      unfold Engine.syscallNumber
      rw [issued.rax]
      rfl
    exact ⟨number ▸ row, congrArg RawArguments.arg1 issued.arguments⟩

private theorem issue_pcs : ∀ r ∈ Coverage.syscallRows,
    (r.2 = 1 → r.1 = 0x40016e) ∧ (r.2 = 16 → r.1 = 0x4000f6) := by decide +kernel

/-- The gate table identifies the instruction and the saved descriptor.
Ledger agreement transfers the status and target of the open description. -/
theorem issueDescriptors_of_ledger {h s w u es inputs} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (agrees : Agrees (pid1FdLedger h) s)
    (ordinary : NsmOrdinary (pid1FdLedger h)) (rows : RunIssueLedgerRows h s)
    (step : Engine.step P s (.run inputs) = .next u es) : RunIssueDescriptors s u := by
  constructor
  · rintro on e n ⟨t, hit, phase, nr, rfl⟩
    obtain ⟨row, fd⟩ := issue_row inv src on step hit phase
    have pc := (issue_pcs _ row).1 (congrArg BitVec.toNat nr)
    obtain ⟨g, slot⟩ := Option.isSome_iff_exists.mp (rows.write on (BitVec.toNat_inj.mp pc))
    obtain ⟨f, live, _, _⟩ := agrees.held _ g slot
    rw [fd]
    exact Option.isSome_of_eq_some live
  · intro on call nr
    obtain ⟨_, hit, phase⟩ := pendingSyscall_lookup call
    obtain ⟨row, fd⟩ := issue_row inv src on step hit phase
    have pc := (issue_pcs _ row).2 (congrArg BitVec.toNat nr)
    obtain ⟨g, slot, nsm⟩ := rows.ioctl on (BitVec.toNat_inj.mp pc)
    obtain ⟨f, live, status, kept⟩ := agrees.held _ g slot
    rw [fd]
    refine ⟨f, live, ?_, ?_⟩
    · exact (kept.eq ⟨by rw [nsm]; nofun, by rw [nsm]; nofun, by rw [nsm]; nofun⟩).trans nsm
    · simpa only [OpenFile.hasFlag, status] using ordinary _ g slot nsm

theorem calls_run_of_ledger_rows {h s w u es inputs} (frame : Pid1FdsFrame)
    (inv : Invariant installed h s w) (src : SourceFacts h s) (sites : SiteFacts h s)
    (rows : RunIssueLedgerRows h s) (step : Engine.step P s (.run inputs) = .next u es) :
    Pid1CallFds u :=
  calls_run_of_issue src.machine sites step
    (issueDescriptors_of_ledger inv src (Sub.Pid1FdSources.agreesAt frame inv src)
      (nsmOrdinary_ledger frame inv src) rows step)

end ProvableZdr.Gate.Proof.Pid1Cases
