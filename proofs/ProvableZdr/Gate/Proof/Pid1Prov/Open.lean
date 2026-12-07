import ProvableZdr.Gate.Census.Prov.Table
import ProvableZdr.Gate.Proof.Machine.Defs

namespace ProvableZdr.Gate.Proof.Pid1Prov
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUser.Syscalls.Files Census.Prov

/-- The kernel records the continuation in the return point. Interpret the
saved argument registers at the two-byte SYSCALL that issued the request. -/
def savedIssueContext (entry : SyscallEntry) : ThreadContext :=
  {entry.context with RIP := BitVec.sub entry.returnPoint.rip (2 : BitVec 64)}

private def checkOpen (pc : Nat) : Bool :=
  match wrapperState pc with
  | none => false
  | some w => decide (pc ≠ 0x401450 ∧ pc ≠ 0x401458 ∧ w.issue ∉ childIssues) &&
    match w.registers .rdi, w.registers .rsi with
    | .literal p, .literal f => decide (p % 4096 + 16 ≤ 4096 ∧
        (Open.Arguments.mk 0 (BitVec.ofNat 64 f) 0).toRequest.pathOnly = false)
    | _, _ => false

private theorem checked : ∀ row ∈ Coverage.syscallRows, row.2 = 2 → checkOpen row.1 = true := by
  decide +kernel

private theorem savedOpen {h s} (mi : MachineInv s) (call : KernelData.PendingSyscall s.external pid1)
    (number : Engine.syscallNumber call.entry.context = 2)
    (facts : HoldsAt gateTable h s (savedIssueContext call.entry)) :
    (Engine.syscallArguments call.entry.context).arg1.toNat % 4096 + 16 ≤ 4096 ∧
      (Open.Arguments.decode (Engine.syscallArguments call.entry.context)).toRequest.pathOnly = false := by
  obtain ⟨_, found, phase⟩ := pendingSyscall_lookup call
  obtain ⟨pc, _, ret, measured, _⟩ :=
    Coverage.pid1SiteNumbers_of_ctx mi.pid1Ctx _ _ found phase 2 (by rw [number]; rfl)
  let ctx := savedIssueContext call.entry
  have ipc : ctx.RIP = pc := by
    change call.entry.returnPoint.rip - 2 = pc
    rw [ret]
    exact BitVec.add_sub_cancel pc 2
  have good := checked _ measured rfl
  obtain ⟨c, mem, vals, _⟩ := cases_of_table facts
  change c ∈ casesAt ctx.RIP.toNat at mem
  rw [ipc] at mem
  cases where_ : wrapperState pc.toNat with
  | none => simp [checkOpen, where_] at good
  | some w =>
    simp only [checkOpen, where_, Bool.and_eq_true, decide_eq_true_eq] at good
    obtain ⟨⟨first, last, parent⟩, ok⟩ := good
    simp only [casesAt, first, last, or_self, ite_false, where_, wrapperCases, parent,
      List.mem_singleton] at mem
    subst c
    cases path : w.registers .rdi <;> cases flags : w.registers .rsi <;>
      simp only [path, flags, Bool.false_eq_true, decide_eq_true_eq] at ok
    next literal.literal p f =>
      have ptr : (Engine.syscallArguments call.entry.context).arg1.toNat = p :=
        literal_of_facts vals path
      have mode : (Engine.syscallArguments call.entry.context).arg2 = BitVec.ofNat 64 f := by
        have v := literal_of_facts vals flags
        change (Engine.syscallArguments call.entry.context).arg2.toNat = f at v
        rw [← v]
        simp
      refine ⟨ptr ▸ ok.1, ?_⟩
      change (Open.Arguments.mk _ (Engine.syscallArguments call.entry.context).arg2 _).toRequest.pathOnly = false
      rw [mode]
      exact ok.2

end ProvableZdr.Gate.Proof.Pid1Prov
