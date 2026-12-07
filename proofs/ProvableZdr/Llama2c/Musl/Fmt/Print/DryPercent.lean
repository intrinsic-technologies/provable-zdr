import ProvableZdr.Llama2c.Musl.Fmt.Print.DryCount
import ProvableZdr.Llama2c.Musl.Fmt.Print.DryDirective

namespace ProvableZdr.Llama2c.Musl.Fmt.Print
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Scan Stdio.Formats

/-- At the start of a conversion, the literal length is zero. The dry
core skips out and calls the ordinary directive parser. -/
theorem dryPercent {c B v m p rest} (f : CoreFrame c B m) (ret : c.Returnable) (null : word c.args 7 = 0#64)
    (bp : v[5].get 64 = B + 320#64) (df : v[22] = c.args[22]) (ctl : savedControls v = savedControls c.args)
    (n : Fin 32) (start : v[14].get 64 = p) (ptr : v[12].get 64 = p)
    (al : (v[0].get 64).setWidth 8 = 37#8) (cnt : v[8].get 64 = BitVec.ofNat 64 n) (limit : v[9].get 64 = 0x7fffffff#64)
    (k : ArgKind) (s : DryText c B p (37 :: UInt8.ofNat k.char :: rest)) (table : DryTable c B k) :
    Scan.Runs 438 (block 3 Fn.printf_core.b3 v m) (DryResult c B) := by
  have first := (s.afterWrites f.kept).head
  have second := (s.tail.afterWrites f.kept).head
  have other : memLoad m (p + 1#64) 8 ≠ 37#8 := by
    change memLoad m (p + 1) 8 ≠ 37#8
    rw [second.2]; change BitVec.ofNat 8 k.char ≠ 37#8; cases k <;> decide
  apply delimiter (N := 358) ptr al first.1 first.2 (.inr ⟨rfl, second.1, other⟩)
  intro w saved pos bx
  apply dryCount (N := 326) f null n 0 (saved.bp ▸ bp) (saved.start ▸ start) pos bx (by simp)
    (saved.count ▸ cnt) (saved.limit ▸ limit)
  intro z m' frame rbp rbx _ zero _ direction control
  apply Scan.Runs.mono
  core_step Fn.printf_core.b12_eval [zero]
  exact dryDirective frame ret null rbp (direction.trans (saved.df.trans df))
    (control.trans (saved.ctrl.trans ctl)) rbx zero k s table
  decide

end ProvableZdr.Llama2c.Musl.Fmt.Print
