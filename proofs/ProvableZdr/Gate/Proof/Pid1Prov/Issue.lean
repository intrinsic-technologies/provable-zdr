import ProvableZdr.Gate.Proof.Pid1Prov.Open

namespace ProvableZdr.Gate.Proof.Pid1Prov
open Spec Spec.Gate LinuxUser LinuxUser.Machine X86.Syntax Census.Prov CallSetup

private def savedRegs : List Reg := [.rax,.rdi,.rsi,.rdx,.r10,.r8,.r9]

private def isLiteral : OperandValue → Bool
  | .literal _ => true
  | _ => false

private def saved (pc : Nat) : Bool :=
  match wrapperState pc with
  | none => false
  | some w => decide (pc ≠ 0x401450 ∧ pc ≠ 0x401458 ∧ ReleasePC.reached pc = true ∧
      ∀ r ∈ registers, isLiteral (w.registers r) = true → r ∈ savedRegs)

private theorem checked : (syscallPCs.map BitVec.toNat).all saved = true := by decide +kernel

private theorem saved_reg {s entry} (issued : Pid1Phase.Issued s entry) {r}
    (listed : r ∈ savedRegs) : (savedIssueContext entry).get r = s.regValue r := by
  simp only [savedRegs, List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact issued.rax
  · exact congrArg Syscalls.RawArguments.arg1 issued.arguments
  · exact congrArg Syscalls.RawArguments.arg2 issued.arguments
  · exact congrArg Syscalls.RawArguments.arg3 issued.arguments
  · exact congrArg Syscalls.RawArguments.arg4 issued.arguments
  · exact congrArg Syscalls.RawArguments.arg5 issued.arguments
  · exact congrArg Syscalls.RawArguments.arg6 issued.arguments

/-- The saved entry carries every asserted wrapper register, including when
later kernel steps park the entry or change the current task or memory. -/
theorem savedIssue_of_table {h s entry} (issued : Pid1Phase.Issued s entry)
    (facts : HoldsAt gateTable h s (ThreadContext.capture s)) (later : List Edge) (u : KernelState) :
    HoldsAt gateTable later u (savedIssueContext entry) := by
  have good := List.all_eq_true.mp checked _ (List.mem_map.mpr ⟨s.RIP, issued.site, rfl⟩)
  have ip : (savedIssueContext entry).RIP = s.RIP := by
    change entry.returnPoint.rip - (2 : BitVec 64) = s.RIP
    rw [issued.ret]
    exact BitVec.add_sub_cancel _ _
  obtain ⟨c, src, vals, _⟩ := cases_of_table facts
  change c ∈ casesAt s.RIP.toNat at src
  cases row : wrapperState s.RIP.toNat with
  | none => simp [saved, row] at good
  | some w =>
    simp only [saved, row, decide_eq_true_eq] at good
    obtain ⟨lo, hi, reached, kept⟩ := good
    simp only [casesAt, lo, hi, or_self, ite_false, row, wrapperCases] at src
    by_cases child : w.issue ∈ childIssues
    · simp [child] at src
    · simp only [child, ite_false, List.mem_singleton] at src
      subst c
      refine ⟨casesAt s.RIP.toNat, by simp [gateTable, ip, reached,pointerCases,noPointerAtIssue issued.site], {values := constantFacts w.registers},
        by simp [casesAt, lo, hi, row, wrapperCases, child], ?_⟩
      refine ⟨?_, by simp, by simp⟩
      intro f mem
      obtain ⟨r, listed, observed⟩ := List.mem_filterMap.mp mem
      cases lit : w.registers r with
      | input g | offset g d => simp [lit] at observed
      | literal n =>
        simp only [lit, Option.some.injEq] at observed
        subst f
        apply exactValue_iff.mpr
        have preserved := kept r listed (by simp [lit, isLiteral])
        rw [saved_reg issued preserved]
        exact literal_of_facts vals lit

end ProvableZdr.Gate.Proof.Pid1Prov
