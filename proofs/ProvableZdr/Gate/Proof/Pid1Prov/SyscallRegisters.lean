import ProvableZdr.Gate.Census.Prov.Table

namespace ProvableZdr.Gate.Proof.Pid1Prov
open Spec Spec.Gate LinuxUser LinuxUser.Machine X86.Syntax Census.Prov CallSetup

private def cloexec : OperandValue → Bool
  | .literal flags => (BitVec.ofNat 64 flags &&& 0x80000) != 0
  | _ => false

private def policy (w : WrapperState) (n : Nat) : Prop :=
  (w.pc, n) ∈ Coverage.syscallRows ∧ n < 2^32 ∧
  n ∈ [0,1,2,3,9,16,34,41,42,57,61,62,228,230,293,318] ∧
  (n = 41 → w.registers .rdi = .literal 40 ∧ w.registers .rsi = .literal 0x80001 ∧
    w.registers .rdx = .literal 0) ∧
  (n = 62 → w.registers .rsi = .literal 9) ∧
  (n = 16 → w.registers .rsi = .literal 0xc0200a00) ∧
  (n = 61 → w.registers .rdx = .literal 0 ∧ w.registers .r10 = .literal 0) ∧
  ((n = 2 ∨ n = 293) → cloexec (w.registers .rsi) = true)

private instance (w : WrapperState) (n : Nat) : Decidable (policy w n) := by
  unfold policy
  infer_instance

private def checkIssue (pc : Nat) : Bool :=
  match wrapperState pc with
  | none => false
  | some w => decide (w.pc = pc ∧ w.issue = pc ∧ pc ≠ 0x401450 ∧ pc ≠ 0x401458) &&
      (if w.issue ∈ childIssues then true else match w.registers .rax with
        | .literal n => decide (policy w n)
        | _ => false)

set_option maxRecDepth 8192 in
private theorem checked : (syscallPCs.map BitVec.toNat).all checkIssue = true := by decide +kernel

/-- The source table supplies the complete tuple used by the PID-1 call
policy. Child-only wrappers have no PID-1 case. Their exclusion at entry
is part of proving preservation of the table. -/
theorem syscall_registers_of_table {h s} (facts : HoldsAt gateTable h s (ThreadContext.capture s))
    (site : s.RIP ∈ syscallPCs) :
    Coverage.Pid1CallRegisters s.RIP (((s.regValue .rax).setWidth 32).setWidth 64).toNat
        (Engine.syscallArguments (ThreadContext.capture s)) ∧
      s.regValue .rax = ((s.regValue .rax).setWidth 32).setWidth 64 := by
  have valid := List.all_eq_true.mp checked _ (List.mem_map.mpr ⟨s.RIP, site, rfl⟩)
  obtain ⟨c, selected, vals, _⟩ := cases_of_table facts
  change c ∈ casesAt s.RIP.toNat at selected
  cases row : wrapperState s.RIP.toNat with
  | none => simp [checkIssue, row] at valid
  | some w =>
    simp only [checkIssue, row, Bool.and_eq_true, decide_eq_true_eq] at valid
    obtain ⟨⟨ip, _, first, last⟩, good⟩ := valid
    simp only [casesAt, first, last, or_self, ite_false, row, wrapperCases] at selected
    by_cases child : w.issue ∈ childIssues
    · simp [child] at selected
    · simp only [child, ite_false, List.mem_singleton] at selected
      subst c
      rw [ite_eq_right child] at good
      cases ra : w.registers .rax with
      | input r | offset _ _ => simp [ra] at good
      | literal n =>
        rw [ra] at good
        obtain ⟨measured, small, allowed, socket, kill, ioctl, wait, flags⟩ :=
          of_decide_eq_true (show decide (policy w n) = true from good)
        have value {r k} (lit : w.registers r = .literal k) :
            s.regValue r = BitVec.ofNat 64 k := by
          rw [← literal_of_facts vals lit]
          change s.regValue r = BitVec.ofNat 64 (s.regValue r).toNat
          simp
        have num := value ra
        have narrow : ((s.regValue .rax).setWidth 32).setWidth 64 = s.regValue .rax := by
          rw [num]
          apply BitVec.toNat_inj.mp
          simp [BitVec.toNat_setWidth, Nat.mod_eq_of_lt small, Nat.mod_eq_of_lt (show n < 2^64 by omega)]
        have nr : (s.regValue .rax).toNat = n := by
          rw [num, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        rw [narrow, nr]
        refine ⟨⟨site, ip ▸ measured, allowed, ?_, ?_, ?_, ?_, ?_⟩, rfl⟩
        · intro eq
          obtain ⟨a,b,d⟩ := socket eq
          exact ⟨value a, value b, value d⟩
        · exact fun eq => value (kill eq)
        · intro eq
          change (s.regValue .rsi).setWidth 32 = _
          rw [value (ioctl eq)]
          rfl
        · exact fun eq => ⟨value (wait eq).1, value (wait eq).2⟩
        · have mask (eq : n = 2 ∨ n = 293) : (s.regValue .rsi &&& 0x80000 != 0) = true := by
            have f := flags eq
            cases rs : w.registers .rsi with
            | input r | offset _ _ => simp [rs, cloexec] at f
            | literal k => rw [value rs]; simpa only [rs, cloexec] using f
          refine ⟨fun eq => mask (.inl eq), ?_, fun eq => mask (.inr eq)⟩
          rintro rfl
          simp at allowed

end ProvableZdr.Gate.Proof.Pid1Prov
