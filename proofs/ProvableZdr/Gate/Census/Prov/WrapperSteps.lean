import ProvableZdr.Gate.Census.Prov.Table

namespace ProvableZdr.Gate.Proof.Census.Prov
open Spec Spec.Gate LinuxUser LinuxUser.Machine X86.Syntax CallSetup

private def instructions : List Instruction := Wrappers.blocks.flatMap Prod.snd
private def operation (pc : Nat) := instructions.find? (fun op => op.pc == pc)

private def ImmediatesFit (op : Instruction) : Prop :=
  match op.source with
  | .immediate n => n < 2^64
  | _ => True

private instance (op : Instruction) : Decidable (ImmediatesFit op) := by
  unfold ImmediatesFit
  split <;> infer_instance

private def Linked (pc : Nat) (op : Instruction) (src dst : WrapperState) : Prop :=
  op.pc = pc ∧ pc < 2^64 ∧ op.next < 2^64 ∧
    pc ≠ 0x401450 ∧ pc ≠ 0x401458 ∧ op.next ≠ 0x401450 ∧ op.next ≠ 0x401458 ∧
    src.issue = dst.issue ∧ ReleasePC.reached op.next = true ∧ ImmediatesFit op ∧
    ∀ r ∈ registers, dst.registers r = op.apply src.registers r

private instance (pc op src dst) : Decidable (Linked pc op src dst) := by unfold Linked; infer_instance

private def check (pc : Nat) : Bool :=
  match operation pc, wrapperState pc with
  | some op, some src =>
    match wrapperState op.next with
    | some dst => decide (Linked pc op src dst)
    | none => false
  | _, _ => false

def wrapperInstructions : List Nat := instructions.map Instruction.pc

set_option maxRecDepth 8192 in
private theorem checked : wrapperInstructions.all check = true := by decide +kernel

private theorem constants_updated {h s op rs u} (valid : ImmediatesFit op)
    (update : Assignment op.dest op.source s u)
    (vals : ∀ f ∈ constantFacts rs, f.Holds h s (ThreadContext.capture s))
    {r n} (literal : (op.apply rs) r = .literal n) : (u.regValue r).toNat = n := by
  rw [update r]
  by_cases eq : r = op.dest
  · rw [ite_eq_left eq]
    simp only [Instruction.apply, eq, ite_true] at literal
    cases origin : op.source with
    | immediate k =>
      simp only [origin, OperandValue.literal.injEq] at literal
      subst n
      simp only [ImmediatesFit, origin] at valid
      exact Nat.mod_eq_of_lt valid
    | copy g =>
      simp only [origin] at literal
      exact literal_of_facts vals literal
    | stack off => simp [origin] at literal
  · rw [ite_eq_right eq]
    simp only [Instruction.apply, ite_eq_right eq] at literal
    exact literal_of_facts vals literal

/-- Preservation of the concrete PID-1 table for every ordinary instruction
inside the 26 syscall prefixes. Successful execution determines the successor. -/
theorem wrapperStep {h s w i u es} (inv : Invariant installed h s w) (on : Control.selected s)
    (site : s.RIP.toNat ∈ wrapperInstructions)
    (facts : HoldsAt gateTable h s (ThreadContext.capture s))
    (step : Engine.step P s (.run i) = .next u es) :
    HoldsAt gateTable (h ++ [⟨s,.run i,u,es⟩]) u (ThreadContext.capture u) := by
  have good := List.all_eq_true.mp checked _ site
  cases o : operation s.RIP.toNat with
  | none => simp [check, o] at good
  | some op =>
    cases a : wrapperState s.RIP.toNat with
    | none => simp [check, o, a] at good
    | some src =>
      cases b : wrapperState op.next with
      | none => simp [check, o, a, b] at good
      | some dst =>
        simp only [check, o, a, b, decide_eq_true_eq] at good
        obtain ⟨addr, _, limit, lo, hi, lo', hi', issue, reached, small, effects⟩ := good
        obtain ⟨block, blockMem, opMem⟩ := List.mem_flatMap.mp
          (show op ∈ instructions from List.mem_of_find?_eq_some o)
        have cert := Wrappers.certified block blockMem op opMem
        have pc : s.RIP = BitVec.ofNat 64 op.pc := by rw [addr]; simp
        have next := (cert.2 inv on pc step).2.2.1
        have landing : u.RIP.toNat = op.next := by
          rw [next]
          exact Nat.mod_eq_of_lt limit
        have regs := cert.1 inv.endpoint.refined.machine on pc step
        obtain ⟨c, member, vals, _⟩ := cases_of_table facts
        change c ∈ casesAt s.RIP.toNat at member
        simp only [casesAt, lo, hi, or_self, ite_false, a, wrapperCases] at member
        by_cases child : src.issue ∈ childIssues
        · simp [child] at member
        · simp only [child, ite_false, List.mem_singleton] at member
          subst c
          have parent : dst.issue ∉ childIssues := issue ▸ child
          refine ⟨casesAt op.next, ?_, {values := constantFacts dst.registers}, ?_, ?_⟩
          · change gateTable u.RIP.toNat = some (casesAt op.next)
            have quiet : ∀ op ∈ instructions, (pointerStoreAt op.next).isNone := by decide +kernel
            simp [gateTable, landing, reached,pointerCases,Option.isNone_iff_eq_none.mp
              (quiet _ (List.mem_of_find?_eq_some o))]
          · simp [casesAt, lo', hi', b, wrapperCases, parent]
          refine ⟨?_, by simp, by simp⟩
          intro f listed
          obtain ⟨r, rr, observed⟩ := List.mem_filterMap.mp listed
          cases lit : dst.registers r with
          | input g | offset g d => simp [lit] at observed
          | literal n =>
            simp only [lit, Option.some.injEq] at observed
            subst f
            apply exactValue_iff.mpr
            exact constants_updated small regs vals ((effects r rr).symm.trans lit)

end ProvableZdr.Gate.Proof.Census.Prov
