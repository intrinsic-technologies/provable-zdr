import ProvableZdr.Gate.Census.Prov.Wrappers

namespace ProvableZdr.Gate.Proof.Census.Prov
open X86.Syntax LinuxUser LinuxUser.Machine
open Spec Spec.Gate

def registers : List Reg :=
  [.rax,.rcx,.rdx,.rbx,.rsp,.rbp,.rsi,.rdi,.r8,.r9,.r10,.r11,.r12,.r13,.r14,.r15]

theorem in_registers (r : Reg) : r ∈ registers := by cases r <;> decide

def exactValue (r : Reg) (n : Nat) : ValueFact :=
  ⟨.reg r, [⟨.base (.constant n), 0, 0⟩]⟩

theorem exactValue_iff {h s ctx r n} :
    (exactValue r n).Holds h s ctx ↔ (ctx.get r).toNat = n := by
  simp [exactValue, ValueFact.Holds, Location.HasValue, Range.Contains, Origin.Denotes,
    Base.Denotes]
  omega

/-- When an operand still refers to an entrance register, a constant-only
consumer has no literal fact for that operand. -/
def constantFacts (rs : SymbolicRegs) : List ValueFact :=
  registers.filterMap fun r => match rs r with
    | .literal n => some (exactValue r n)
    | _ => none

theorem literal_of_facts {h s ctx rs} (facts : ∀ f ∈ constantFacts rs, f.Holds h s ctx)
    {r n} (value : rs r = .literal n) : (ctx.get r).toNat = n := by
  exact exactValue_iff.mp (facts _ (List.mem_filterMap.mpr ⟨r, in_registers r, by simp [value]⟩))

/-- The source register file before each instruction and at the issue site. -/
def prefixStates (issue : Nat) : List Instruction → SymbolicRegs → List (Nat × SymbolicRegs)
  | [], rs => [(issue, rs)]
  | op :: ops, rs => (op.pc, rs) :: prefixStates issue ops (op.apply rs)

def childIssues : List Nat := [0x400136,0x400190,0x4001b4,0x400255,0x4002ae,0x4002ce,0x400367]

structure WrapperState where
  pc : Nat
  issue : Nat
  registers : SymbolicRegs

def wrapperStates : List WrapperState := Wrappers.blocks.flatMap fun (issue, ops) =>
  (prefixStates issue ops .input).map fun (pc, rs) => ⟨pc, issue, rs⟩

def wrapperState (pc : Nat) : Option WrapperState := wrapperStates.find? (fun row => row.pc == pc)

/-- Excluding child-only prefixes is an actor obligation on ingress to those
prefixes. The instruction certificates themselves apply to arbitrary inputs. -/
def wrapperCases (w : WrapperState) : List Case :=
  if w.issue ∈ childIssues then [] else [{ values := constantFacts w.registers }]

end ProvableZdr.Gate.Proof.Census.Prov
