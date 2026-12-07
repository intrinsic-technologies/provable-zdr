import ProvableZdr.Mallocng.ScratchDepth.Interior.Observe.Sites
import ProvableZdr.Mallocng.ScratchDepth.Interior.Instruction

namespace ProvableZdr.Mallocng.ScratchDepth.Interior.Observe
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs ProvableZdr.Llama2c.Img

def GuardedOp {n m} (map : RegMap) (pc : BitVec 64) (ops : Ops (OpOn KernelData) n m) : Prop :=
  ∀ (s : KernelState) {v w k u}, At map v s → ops.eval (dialect code) v k = some (w,u) → (requirement pc).holds s

theorem ordinaryOp {n m map pc} {ops : Ops (OpOn KernelData) n m} (h : requirement pc = .ordinary) :
    GuardedOp map pc ops := by intro s v w k u at_ ran; rw [h]; trivial

/-- At a nonterminal instruction the operands must evaluate. Every terminal
    in a live allocator block is ordinary. Trap-only blocks fail the entry liveness test. -/
inductive Guarded : {n : Nat} → InstrsOn KernelData Target Target.sig n → Prop
  | last {n map pc bytes left body} (ordinary : requirement pc = .ordinary) :
      Guarded (n := n) (.last map pc bytes left body)
  | cons {n m map pc bytes ops tail} (valid : GuardedOp map pc ops) (rest : Guarded (n := m) tail) :
      Guarded (n := n) (.cons map pc bytes ops tail)

theorem Guarded.drop {n} {is : InstrsOn KernelData Target Target.sig n} (h : Guarded is)
    (i : Nat) : Guarded (is.drop i).2 := by
  induction h generalizing i with
  | last known => cases i <;> exact .last known
  | cons head tail ih =>
    cases i with
    | zero => exact .cons head tail
    | succ i => exact ih i

private def ordinary : {n : Nat} → InstrsOn KernelData Target Target.sig n → Bool
  | _, .last _ pc _ _ _ => requirement pc == .ordinary
  | _, .cons _ pc _ _ rest => requirement pc == .ordinary && ordinary rest

private theorem ofOrdinary {n} (is : InstrsOn KernelData Target Target.sig n)
    (h : ordinary is = true) : Guarded is := by
  induction is with
  | last => exact .last (beq_iff_eq.mp h)
  | cons _ _ _ _ _ ih =>
    obtain ⟨here,more⟩ := Bool.and_eq_true_iff.mp h
    exact .cons (ordinaryOp (beq_iff_eq.mp here)) (ih more)

abbrev Start := InstrsOn KernelData Target Target.sig Reg.count

def GuardedBlock (is : Start) : Prop := (4,4) ∈ is.map → Guarded is

def quick (is : Start) : Bool := decide ((4,4) ∉ is.map) || ordinary is

theorem quick_sound {is : Start} (h : quick is = true) : GuardedBlock is := by
  intro live; unfold quick at h
  simp only [live,not_true_eq_false,decide_false,Bool.false_or] at h
  exact ofOrdinary _ h

/-- The native guard on the actual SSA operands entails the one-cache-line condition. -/
theorem line_of_exec {p : BitVec 64} {addr : KernelState → BitVec 64} {len : Nat} {R e args k val u}
    (ran : OpOn.eval code (.exec p (ForAllInputs (DataLockedRmwPre p addr len)) e R) args k = some (val,u)) :
    InLine (addr (Op.state p R args k)) len := by
  simp only [OpOn.eval] at ran
  split at ran
  · rename_i guard
    exact ((forAllInputs_dataLockedRmwPre (Op.state_RIP_kernel R args k)).mp guard.1).2
  · contradiction

theorem exec_tail {n m p addr len e} {R : List Reg} {xs : Vector (Fin n) R.length} {more : Ops (OpOn KernelData) (n+1) m}
    {v w k u} (ran : (Ops.letOp (.exec p (ForAllInputs (DataLockedRmwPre p addr len)) e R) xs more).eval
        (dialect code) v k = some (w,u)) : InLine (addr (Op.state p R (v.select xs) k)) len := by
  simp only [Ops.eval] at ran
  split at ran
  · rename_i eqn
    exact line_of_exec (e := e) eqn
  · contradiction

end ProvableZdr.Mallocng.ScratchDepth.Interior.Observe
