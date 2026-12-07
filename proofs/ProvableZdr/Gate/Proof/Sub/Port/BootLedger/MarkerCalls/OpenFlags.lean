import ProvableZdr.Gate.Proof.Pid1Prov.Open
import ProvableZdr.Gate.Proof.Sub.Pid1Table.Step

/-! # Boot ledger: the flags of the two boot `open` wrappers

The PID-1 table at the issuing `SYSCALL` of the marker `open` (0x400386) and of the NSM `open`
(0x4003a6) gives the wrapper's literal flags: `O_RDONLY|O_CLOEXEC` (0x80000) and
`O_RDWR|O_CLOEXEC` (0x80002). Neither is the model file's `O_WRONLY|O_TRUNC|O_CLOEXEC` (0x80201). -/

namespace ProvableZdr.Gate.Proof.Boot
open Spec Spec.Gate LinuxUser LinuxUser.Machine Census.Prov Pid1Prov

namespace K2a

/-- The wrapper at `pc` is an ordinary wrapper whose flags register holds the literal `f`. -/
def flagsAt (pc f : Nat) : Bool :=
  match wrapperState pc with
  | none => false
  | some w => decide (pc ≠ 0x401450 ∧ pc ≠ 0x401458 ∧ w.issue ∉ childIssues) &&
    match w.registers .rsi with
    | .literal g => g == f
    | _ => false

theorem flags_of_table {h s} {entry : SyscallEntry} {pc f : Nat} (good : flagsAt pc f = true)
    (facts : HoldsAt gateTable h s (savedIssueContext entry))
    (here : (savedIssueContext entry).RIP.toNat = pc) :
    (Engine.syscallArguments entry.context).arg2.toNat = f := by
  obtain ⟨c, mem, vals, _⟩ := cases_of_table facts
  rw [here] at mem
  cases where_ : wrapperState pc with
  | none => simp [flagsAt, where_] at good
  | some w =>
    simp only [flagsAt, where_, Bool.and_eq_true, decide_eq_true_eq] at good
    obtain ⟨⟨first, last, parent⟩, ok⟩ := good
    simp only [casesAt, first, last, or_self, ite_false, where_, wrapperCases, parent,
      List.mem_singleton] at mem
    subst c
    cases flags : w.registers .rsi <;> simp only [flags, Bool.false_eq_true] at ok
    next g =>
      have v := literal_of_facts vals flags
      have gf : g = f := by simpa using ok
      subst gf
      exact v

theorem marker_flags_good : flagsAt 0x400386 0x80000 = true := by decide +kernel
theorem nsm_flags_good : flagsAt 0x4003a6 0x80002 = true := by decide +kernel
theorem marker_row : (gateTable 0x400386).isSome = true := by decide +kernel
theorem nsm_row : (gateTable 0x4003a6).isSome = true := by decide +kernel

/-- The flags of a carried PID-1 call issued at either boot `open`. -/
theorem boot_open_flags {h s task entry} (rows : Sub.Pid1Table.SavedRows h s)
    (found : s.external.task? pid1 = some task) (carries : Coverage.Carries task.phase entry)
    (pc : (savedIssueContext entry).RIP.toNat = 0x400386 ∨
      (savedIssueContext entry).RIP.toNat = 0x4003a6) :
    (Engine.syscallArguments entry.context).arg2 ≠ 0x80201 := by
  have carried : task.phase = .syscall entry ∨ (∃ wait, task.phase = .blocked entry wait) ∨
      ∃ code, task.phase = .interrupted entry code := by
    rcases carries with ph | ⟨wait, ph⟩ | ⟨code, ph⟩
    · exact .inl ph
    · exact .inr (.inl ⟨wait, ph⟩)
    · exact .inr (.inr ⟨code, ph⟩)
  intro bad
  have n := congrArg BitVec.toNat bad
  rcases pc with p | p
  · have facts := (rows task found).2 entry carried (by rw [p]; exact marker_row)
    have v := flags_of_table marker_flags_good facts p
    rw [n] at v; cases v
  · have facts := (rows task found).2 entry carried (by rw [p]; exact nsm_row)
    have v := flags_of_table nsm_flags_good facts p
    rw [n] at v; cases v

/-- The wrapper at `pc` is an ordinary wrapper whose register `r` holds the literal `f`. -/
def regAt (pc : Nat) (r : X86.Syntax.Reg) (f : Nat) : Bool :=
  match wrapperState pc with
  | none => false
  | some w => decide (pc ≠ 0x401450 ∧ pc ≠ 0x401458 ∧ w.issue ∉ childIssues) &&
    match w.registers r with
    | .literal g => g == f
    | _ => false

theorem reg_of_table {h s} {entry : SyscallEntry} {pc f : Nat} {r : X86.Syntax.Reg}
    (good : regAt pc r f = true)
    (facts : HoldsAt gateTable h s (savedIssueContext entry))
    (here : (savedIssueContext entry).RIP.toNat = pc) :
    ((savedIssueContext entry).get r).toNat = f := by
  obtain ⟨c, mem, vals, _⟩ := cases_of_table facts
  rw [here] at mem
  cases where_ : wrapperState pc with
  | none => simp [regAt, where_] at good
  | some w =>
    simp only [regAt, where_, Bool.and_eq_true, decide_eq_true_eq] at good
    obtain ⟨⟨first, last, parent⟩, ok⟩ := good
    simp only [casesAt, first, last, or_self, ite_false, where_, wrapperCases, parent,
      List.mem_singleton] at mem
    subst c
    cases value : w.registers r <;> simp only [value, Bool.false_eq_true] at ok
    next g =>
      have v := literal_of_facts vals value
      have gf : g = f := by simpa using ok
      subst gf
      exact v

theorem marker_path_good : regAt 0x400386 .rdi 0x4070f2 = true := by decide +kernel

/-- The path pointer of a PID-1 `syscall`-phase call issued at the marker `open`. -/
theorem marker_path_ptr {h s task entry} (rows : Sub.Pid1Table.SavedRows h s)
    (found : s.external.task? pid1 = some task) (ph : task.phase = .syscall entry)
    (pc : (savedIssueContext entry).RIP.toNat = 0x400386) :
    (Engine.syscallArguments entry.context).arg1.toNat = 0x4070f2 := by
  have facts := (rows task found).2 entry (.inl ph) (by rw [pc]; exact marker_row)
  exact reg_of_table marker_path_good facts pc

end K2a
end ProvableZdr.Gate.Proof.Boot
