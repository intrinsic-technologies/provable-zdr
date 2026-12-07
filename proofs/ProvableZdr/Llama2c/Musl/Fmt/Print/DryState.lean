import ProvableZdr.Llama2c.Musl.Fmt.Print.DryExit
import ProvableZdr.Llama2c.Musl.Fmt.Print.Spec
import ProvableZdr.Llama2c.Img.Evals267
import ProvableZdr.Llama2c.Img.Evals268
import ProvableZdr.Llama2c.Img.Evals269

namespace ProvableZdr.Llama2c.Musl.Fmt.Print
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Scan Stdio.Formats

private theorem statePC : place_printf_core.pc Fn.printf_core.code 294 = 0x409818#64 := by decide +kernel
private theorem stateDisp : place_printf_core.rel32 Fn.printf_core.code 2 = 0xa3e1#32 := by decide +kernel

/-- After parsing an ordinary directive, the dry pass uses the bare-state
table byte to select the nonpositional return before the call to pop_arg. -/
theorem dryState {c B m v} (f : CoreFrame c B m) (ret : c.Returnable) (null : word c.args 7 = 0#64)
    (bp : v[5].get 64 = B + 320#64) (df : v[22] = c.args[22]) (ctl : savedControls v = savedControls c.args)
    (k : ArgKind) (charRead : Readable m (word v 3) 1) (charVal : memLoad m (word v 3) 8 = BitVec.ofNat 8 k.char)
    (state : v[10].get 64 = 0#64) (argpos : memLoad m (B + 112#64) 32 = 0xffffffff#32)
    (tableRead : Readable m (stateWord k).addr 1)
    (tableVal : memLoad m (stateWord k).addr 8 = BitVec.ofNat 8 k.code) :
    Scan.Runs 140 (block 89 Fn.printf_core.b89 v m) (DryResult c B) := by
  have fr := f.region
  have hs := f.kept.space
  unfold word at charRead charVal
  cases k <;> (
    dsimp only [stateWord, ArgKind.char, ArgKind.code] at charVal tableRead tableVal
    simp only [Nat.reduceSub, BitVec.reduceAdd] at charVal tableRead tableVal
    apply Scan.Runs.mono
    core_step Fn.printf_core.b89_eval [charRead, charVal]
    core_step Fn.printf_core.b90_eval [state, statePC, stateDisp, tableRead, tableVal, BitVec.zero_add]
    core_step Fn.printf_core.b91_eval []
    core_step Fn.printf_core.b92_eval []
    core_step Fn.printf_core.b93_eval [bp, fr.rdL, argpos]
    core_step Fn.printf_core.b106_eval [bp, fr.rdL, f.file, null]
    exact dryZero f ret (by exact bp) df ctl
    decide)

end ProvableZdr.Llama2c.Musl.Fmt.Print
