import ProvableZdr.Gate.Census.Prov.Facts
import ProvableZdr.Gate.Contracts.CallSetup.MeasuredAssignment

namespace ProvableZdr.Gate.Proof.Census.Prov
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86.Machine X86.Syntax X86.UserProcess X86Proofs CallSetup

/-- The full GPR result of one instruction, stated against an actual engine step. -/
def Assigns (pc : BitVec 64) (d : Reg) (src : RegisterSource) : Prop :=
  ∀ {h s i u es}, Control.MachineControl h s → Control.selected s → s.RIP = pc →
    Engine.step P s (.run i) = .next u es → Assignment d src s u

private def regId (r : Reg) : BitVec 5 := BitVec.ofNat 5 r.fin.val

private theorem regId_injective {a b : Reg} (eq : regId a = regId b) : a = b := by
  cases a <;> cases b <;> first | rfl | contradiction

def writesOnlyReg (cs : List Component) (dst : Reg) : Bool :=
  cs.all fun c => match c with
    | .reg index => index == regId dst
    | _ => true

private theorem assignment {e : X86Proofs.Effect} {s u : KernelState} {d : Reg} {src : RegisterSource}
    (eff : e.Holds s u) (only : writesOnlyReg e.components d = true)
    (value : u.regValue d = src.value s) : Assignment d src s u := by
  intro r
  by_cases eq : r = d
  · subst r; exact value.trans (ite_eq_left rfl).symm
  · rw [ite_eq_right eq]
    have outside : Component.reg (regId r) ∉ e.components := by
      intro mem
      have member := List.all_eq_true.mp only _ mem
      exact eq (regId_injective (beq_iff_eq.mp member))
    have same := eff.agrees.agree (.reg (regId r)) outside rfl
    cases r <;> exact same

theorem assignGate (row : GateEffectSite) (d : Reg) (src : RegisterSource)
    (value : ∀ s i u, (row.effect (attemptState s i)).Holds s u → u.regValue d = src.value s)
    (only : ∀ t, writesOnlyReg (row.effect t).components d = true := by intro _; rfl) :
    Assigns row.pc d src := by
  intro h s i u es m selected pc run
  have eff := (row.step m selected pc run).1
  exact assignment eff (only _) (value _ _ _ eff)

theorem assignFast (row : FastEffectSite) (d : Reg) (src : RegisterSource)
    (value : ∀ s i u, (row.effect (attemptState s i)).Holds s u → u.regValue d = src.value s)
    (only : ∀ t, writesOnlyReg (row.effect t).components d = true := by intro _; rfl) :
    Assigns row.pc d src := by
  intro h s i u es m selected pc run
  have eff := (row.step m selected pc run).1
  exact assignment eff (only _) (value _ _ _ eff)

/-- Symbolic state of a straight-line wrapper prefix. Each expression is an
exact function of its entrance registers. -/
inductive OperandValue where
  | literal (n : Nat)
  | input (reg : Reg)
  | offset (base : OperandValue) (displacement : Nat)
  deriving DecidableEq

def OperandValue.eval (input : Reg → BitVec 64) : OperandValue → BitVec 64
  | .literal n => BitVec.ofNat 64 n
  | .input r => input r
  | .offset b d => b.eval input + BitVec.ofNat 64 d

abbrev SymbolicRegs := Reg → OperandValue

structure Instruction where
  pc : Nat
  next : Nat
  dest : Reg
  source : RegisterSource
  deriving DecidableEq

def Instruction.apply (op : Instruction) (rs : SymbolicRegs) : SymbolicRegs := fun r =>
  if r = op.dest then match op.source with
    | .immediate n => .literal n
    | .stack off => .offset (rs .rsp) off
    | .copy g => rs g
  else rs r

def Matches (rs : SymbolicRegs) (input : Reg → BitVec 64) (s : KernelState) : Prop :=
  ∀ r, s.regValue r = (rs r).eval input

def Instruction.Certified (op : Instruction) : Prop :=
  Assigns (BitVec.ofNat 64 op.pc) op.dest op.source ∧
  StepSpec (BitVec.ofNat 64 op.pc) (.ord .keep (.fall (BitVec.ofNat 64 op.next)))

/-- Establish the successor register file on the engine step that actually
took place, including registers not mentioned by the wrapper. -/
theorem Instruction.run {op : Instruction} (cert : op.Certified) {h s w i u es rs input}
    (inv : Invariant installed h s w) (on : Control.selected s) (pc : s.RIP = BitVec.ofNat 64 op.pc)
    (before : Matches rs input s) (step : Engine.step P s (.run i) = .next u es) :
    u.RIP = BitVec.ofNat 64 op.next ∧ Matches (op.apply rs) input u := by
  refine ⟨(cert.2 inv on pc step).2.2.1, ?_⟩
  intro r
  rw [cert.1 inv.endpoint.refined.machine on pc step r]
  by_cases eq : r = op.dest
  · rw [ite_eq_left eq]
    simp only [Instruction.apply, eq, ite_true]
    cases src : op.source with
    | immediate n => rfl
    | copy g => exact before g
    | stack off => exact congrArg (· + BitVec.ofNat 64 off) (before .rsp)
  · simpa only [Instruction.apply, ite_eq_right eq] using before r

end ProvableZdr.Gate.Proof.Census.Prov
