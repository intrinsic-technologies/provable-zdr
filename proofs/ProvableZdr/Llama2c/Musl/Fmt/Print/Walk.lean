import ProvableZdr.Llama2c.Musl.Fmt.Print.Frame

namespace ProvableZdr.Llama2c.Musl.Fmt.Print
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Scan

/-- A finite path to a particular core block, with its live registers and memory. -/
def Walk (bound : Nat) (start : Thread KernelData) (label : Nat) (body : Placement → Body KernelData)
    (post : Regs → KernelData → Prop) : Prop :=
  ∃ v m, StepsLe image bound start (block label body v m) ∧ post v m

theorem Walk.step {v m b body next n j target post}
    (edge : (block b body v m).blockStep image = .next next)
    (size : max 1 (Fn.printf_core.counts b).length ≤ 16)
    (rest : Walk n next j target post) : Walk (16+n) (block b body v m) j target post := by
  obtain ⟨w,k,path,h⟩ := rest
  exact ⟨w,k,(StepsLe.blockAt lookupCore edge size).trans path,h⟩

theorem Walk.here {v m b body post} (h : post v m) : Walk 0 (block b body v m) b body post :=
  ⟨v,m,StepsLe.refl ..,h⟩

macro "emit_step " e:ident " [" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  apply Walk.step
  case size => decide
  case edge =>
    rw [Thread.blockStep_enter lookupCore, $e:ident]
    scan_simp [Thread.enter_of_func lookupCore, Fn.printf_core.ir, Bool.not_eq_true', beq_eq_false_iff_ne,
      BitVec.reduceSignExtend, BitVec.reduceToInt, Refine.cmpSpec_lt, Refine.cmpSpec_ge, $ts,*]
    rfl))

end ProvableZdr.Llama2c.Musl.Fmt.Print
