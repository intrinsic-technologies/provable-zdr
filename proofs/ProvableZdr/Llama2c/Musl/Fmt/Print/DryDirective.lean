import ProvableZdr.Llama2c.Musl.Fmt.Print.DryState
import ProvableZdr.Llama2c.Musl.Fmt.Print.DryInput
import ProvableZdr.Llama2c.Img.Evals260
import ProvableZdr.Llama2c.Img.Evals261
import ProvableZdr.Llama2c.Img.Evals263
import ProvableZdr.Llama2c.Img.Evals264

namespace ProvableZdr.Llama2c.Musl.Fmt.Print
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Scan Stdio.Formats

attribute [local irreducible] X86Proofs.memStore

set_option maxHeartbeats 2000000 in
/-- A percent followed immediately by s or d has no position, flags, width
or precision. The parser writes three local words before dispatching. -/
theorem dryDirective {c B m v p rest} (f : CoreFrame c B m) (ret : c.Returnable)
    (null : word c.args 7 = 0#64) (bp : v[5].get 64 = B + 320#64)
    (df : v[22] = c.args[22]) (ctl : savedControls v = savedControls c.args)
    (bx : v[3].get 64 = p) (len : v[12].get 64 = 0#64) (k : ArgKind)
    (s : DryText c B p (37 :: UInt8.ofNat k.char :: rest)) (table : DryTable c B k) :
    Scan.Runs 310 (block 20 Fn.printf_core.b20 v m) (DryResult c B) := by
  have fr := f.region
  have hs := f.kept.space
  have first := (s.tail.afterWrites f.kept).head
  have rd : Readable m (p + 1#64) 1 := first.1
  have ch : memLoad m (p + 1#64) 8 = BitVec.ofNat 8 k.char := first.2
  let m₁ := memStore m (B + 112#64) (0xffffffff#32)
  let m₂ := memStore m₁ (B + 96#64) (0#32)
  let m₃ := memStore m₂ (B + 136#64) (0xffffffff#32)
  have f₁ : CoreFrame c B m₁ := f.store32 _ (by decide) _
  have f₂ : CoreFrame c B m₂ := f₁.store32 _ (by decide) _
  have f₃ : CoreFrame c B m₃ := f₂.store32 _ (by decide) _
  have pos : memLoad m₃ (B + 112#64) 32 = 0xffffffff#32 := by
    dsimp only [m₃, m₂, m₁]
    scan_simp [fr.skipL, fr.hitL]
  have after_ := (s.tail.afterWrites f₃.kept).head
  obtain ⟨tableRd, tableVal⟩ := table.afterWrites f₃.kept
  have resume (w : Regs) (ptr : word w 3 = p + 1#64) (rbp : word w 5 = B + 320#64)
      (d : w[22] = c.args[22]) (cc : savedControls w = savedControls c.args) (bare : w[10].get 64 = 0#64) :
      Scan.Runs 140 (block 89 Fn.printf_core.b89 w m₃) (DryResult c B) :=
    dryState f₃ ret null rbp d cc k (ptr ▸ after_.1) (ptr ▸ after_.2) bare pos tableRd tableVal
  cases k <;> (
    dsimp only [ArgKind.char] at ch
    apply Scan.Runs.mono
    core_step Fn.printf_core.b20_eval [bx, rd, ch]
    core_step Fn.printf_core.b22_eval [bp, fr.wrL]
    core_step Fn.printf_core.b23_eval []
    core_step Fn.printf_core.b26_eval []
    core_step Fn.printf_core.b55_eval [len]
    core_step Fn.printf_core.b48_eval []
    core_step Fn.printf_core.b56_eval []
    core_step Fn.printf_core.b57_eval []
    core_step Fn.printf_core.b84_eval [bp, len, fr.wrL]
    core_step Fn.printf_core.b85_eval []
    exact resume _ (congrArg (· + 1#64) bx) bp df ctl rfl
    decide)

end ProvableZdr.Llama2c.Musl.Fmt.Print
