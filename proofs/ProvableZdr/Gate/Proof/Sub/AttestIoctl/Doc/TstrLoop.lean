import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.MapMaxWalk
import ProvableZdr.Gate.Census.Rows.F406060
import ProvableZdr.Gate.Proof.Sub.Kept.RegRows.R406060
import ProvableZdr.Gate.Proof.WriteCensus.Rows.W406060

/-! # The UTF-8 loop of `Dec::tstr`

`0x4060de..0x406286` checks the text bytes. The contract does not state UTF-8 validity, so the
loop is crossed with the census only: every instruction there keeps the stack, stores nothing
(`W406060`), assigns none of `rax rcx rbx rsp r12 r13 r14 r15` (`R406060`), and falls or branches
inside the loop or to its exits `0x40628c` (accept) and `0x406295` (reject) (`F406060`). -/

namespace ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.Tstr
open Spec Spec.Gate LinuxUser LinuxUserProofs CryptoBridge CallSetup Census
open ProvableZdr.Gate.Proof.WriteCensus

/-- A PC of the loop. -/
def inLoop (pc : Nat) : Bool :=
  decide (0x4060de ≤ pc) && decide (pc ≤ 0x406286) && F406060.entries.any fun e => e.1.toNat == pc

/-- A successor allowed from the loop. -/
def loopNext (n : BitVec 64) : Bool := inLoop n.toNat || n == 0x40628c || n == 0x406295

def loopKind : StepKind → Bool
  | .ord .keep (.fall n) => loopNext n
  | .ord .keep (.branch t none) => loopNext t
  | .ord .keep (.branch t (some f)) => loopNext t && loopNext f
  | _ => false

/-- The registers the loop keeps. -/
def loopKept : List X86.Syntax.Reg := [.rax, .rcx, .rbx, .rsp, .r12, .r13, .r14, .r15]

def loopOk : Bool := F406060.entries.all fun e =>
  !(decide (0x4060de ≤ e.1.toNat) && decide (e.1.toNat ≤ 0x406286)) ||
    (loopKind e.2 &&
      (Sub.Kept.RegRows.R406060.rows.any fun r =>
        r.1 == e.1.toNat && loopKept.all fun k => !r.2.contains k) &&
      W406060.entries.contains (e.1, .none))

theorem loopOk_true : loopOk = true := by decide +kernel

/-- **One instruction of the loop.** -/
theorem loop_step {h x w y i es} (inv : Invariant installed h x w) (sel : Control.selected x)
    (pc : inLoop x.RIP.toNat = true) (step : Engine.step P x (.run i) = .next y es) :
    Control.selected y ∧ loopNext y.RIP = true ∧
      (∀ r ∈ loopKept, y.regValue r = x.regValue r) ∧
      (∀ z, Control.gateByte y z = Control.gateByte x z) := by
  simp only [inLoop, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, beq_iff_eq] at pc
  obtain ⟨⟨lo, hi⟩, e, mem, he⟩ := pc
  have pcEq : x.RIP = e.1 := (BitVec.toNat_inj.mp he).symm
  have ok := List.all_eq_true.mp loopOk_true e mem
  simp only [he, lo, hi, decide_true, Bool.and_self, Bool.not_true, Bool.false_or,
    Bool.and_eq_true] at ok
  obtain ⟨⟨kind, regs⟩, wr⟩ := ok
  -- Registers.
  simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at regs
  obtain ⟨r, rmem, rpc, rkeep⟩ := regs
  have regKept : ∀ k ∈ loopKept, y.regValue k = x.regValue k := by
    intro k km
    have nk := List.all_eq_true.mp rkeep k km
    simp only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at nk
    exact Sub.Kept.RegRows.R406060.rows_spec r rmem inv sel rpc.symm step k nk
  -- Memory.
  have memKept : ∀ z, Control.gateByte y z = Control.gateByte x z := by
    have wmem : (e.1, WriteKind.none) ∈ W406060.entries := by
      simpa [List.contains_eq_mem] using wr
    have spec := W406060.write_region _ wmem inv sel pcEq step
    exact fun z => spec.1 z (fun no => no)
  -- Successor and selection.
  have spec := F406060.step_region e mem inv sel pcEq step
  obtain ⟨pc0, k⟩ := e
  simp only at spec kind
  have selY (row : Pid1Phase.RunRow x y) : Control.selected y :=
    ⟨row.current.trans sel.1, by rw [row.task]; exact sel.2⟩
  cases k with
  | sys => simp [loopKind] at kind
  | ord se np =>
    obtain ⟨row, _, next⟩ := spec
    refine ⟨selY row, ?_, regKept, memKept⟩
    cases se <;> cases np <;> simp only [loopKind] at kind
    all_goals try exact absurd kind Bool.false_ne_true
    case keep.fall n =>
      obtain ⟨rip, -⟩ := next
      rw [rip]; exact kind
    case keep.branch t f =>
      cases f with
      | none =>
        simp only [loopKind] at kind
        obtain ⟨-, -, -, -, rip | ⟨_, no, _⟩⟩ := next
        · rw [rip]; exact kind
        · cases no
      | some f =>
        simp only [loopKind, Bool.and_eq_true] at kind
        obtain ⟨-, -, -, -, rip | ⟨_, eq, rip, -⟩⟩ := next
        · rw [rip]; exact kind.1
        · cases eq; rw [rip]; exact kind.2

end ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.Tstr
