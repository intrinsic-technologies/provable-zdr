import ProvableZdr.Llama2c.Musl.Fmt.Print.Frame
import ProvableZdr.Llama2c.Img.Evals270
import ProvableZdr.Llama2c.Img.Evals328

namespace ProvableZdr.Llama2c.Musl.Fmt.Print
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Scan

def DryResult (c : Call) (B : BitVec 64) (o : CFG.Output Value KernelData Reg.count) : Prop :=
  c.Returns o ∧ word o.values 0 = 0 ∧ o.values[22] = c.args[22] ∧ KeptBytes c.mem o.store [(B, 328)]

macro "core_step " e:ident " [" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  apply Scan.Runs.stepK lookupCore 16
  case hN => decide
  case h =>
    rw [Thread.blockStep_enter lookupCore, $e:ident]
    scan_simp [Thread.enter_of_func lookupCore, Fn.printf_core.ir, Bool.not_eq_true', beq_eq_false_iff_ne,
      BitVec.reduceSignExtend, BitVec.reduceToInt, Refine.cmpSpec_lt, Refine.cmpSpec_ge, $ts,*]
    rfl))

/-- Both dry exits reach the instruction that clears R8D before the shared epilogue. -/
theorem dryZero {c B m v} (f : CoreFrame c B m) (ret : c.Returnable)
    (bp : word v 5 = B + 320#64) (df : v[22] = c.args[22]) (ctl : savedControls v = savedControls c.args) :
    Scan.Runs 28 (block 109 Fn.printf_core.b109 v m) (DryResult c B) := by
  have finish (w : Regs) (zero : word w 8 = 0#64) (bp' : word w 5 = B + 320#64)
      (df' : w[22] = c.args[22]) (ctl' : savedControls w = savedControls c.args) :
      Scan.Runs 12 (block 567 Fn.printf_core.b567 w m) (DryResult c B) := by
    obtain ⟨o, run, abi, store, n, d⟩ := coreReturn f ret bp' df' ctl'
    exact ⟨o, run, abi, by rw [n, zero]; rfl, d, store ▸ f.kept⟩
  apply Scan.Runs.mono
  core_step Fn.printf_core.b109_eval []
  exact finish _ rfl bp df ctl
  decide

theorem dryNul {c B m v} (f : CoreFrame c B m) (ret : c.Returnable) (null : word c.args 7 = 0#64)
    (bp : word v 5 = B + 320#64) (df : v[22] = c.args[22]) (ctl : savedControls v = savedControls c.args) :
    Scan.Runs 60 (block 554 Fn.printf_core.b554 v m) (DryResult c B) := by
  have fr := f.region
  have hs := f.kept.space
  have g5 : v[5].get 64 = B + 320#64 := bp
  apply Scan.Runs.mono
  core_step Fn.printf_core.b554_eval [g5, fr.rdL, f.file, null]
  core_step Fn.printf_core.b555_eval [g5, fr.rdL, f.positional]
  exact dryZero f ret bp df ctl
  decide

end ProvableZdr.Llama2c.Musl.Fmt.Print
