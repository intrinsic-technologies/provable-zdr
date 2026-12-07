import ProvableZdr.Llama2c.Musl.Fmt.Print.DryCount
import ProvableZdr.Llama2c.Img.Evals260

namespace ProvableZdr.Llama2c.Musl.Fmt.Print
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Scan

/-- The old count is zero on the first iteration and on reentry after the
initial literal. The latter carries its length in R15D. -/
theorem dryHead {c B v m p b N} (f : CoreFrame c B m) (ret : c.Returnable) (null : word c.args 7 = 0#64)
    (bp : v[5].get 64 = B + 320#64) (df : v[22] = c.args[22]) (ctl : savedControls v = savedControls c.args)
    (n : Fin 32) (ptr : v[14].get 64 = p) (cnt : v[8].get 64 = 0#64) (prev : v[15].get 64 = BitVec.ofNat 64 n)
    (read : Readable m p 1) (byte : memLoad m p 8 = b)
    (next : b ≠ 0#8 → ∀ (z : Regs), z[5].get 64 = B + 320#64 → z[12].get 64 = p → z[14].get 64 = p →
      (z[0].get 64).setWidth 8 = b → z[8].get 64 = BitVec.ofNat 64 n → z[9].get 64 = 0x7fffffff#64 →
      z[22] = c.args[22] → savedControls z = savedControls c.args →
      Scan.Runs N (block 3 Fn.printf_core.b3 z m) (DryResult c B)) :
    Scan.Runs (124 + N) (block 14 Fn.printf_core.b14 v m) (DryResult c B) := by
  have cond : ∀ j : Fin 32, ¬ (2147483647 : Int) < ((BitVec.ofNat 64 j).setWidth 32).toInt := by decide +kernel
  have narrow (x : BitVec 8) : (x.setWidth 64).setWidth 8 = x := by simp
  have ext : ∀ j : Fin 32, ((BitVec.ofNat 64 j).setWidth 32).setWidth 64 = BitVec.ofNat 64 j := by decide +kernel
  have fits := cond n
  apply Scan.Runs.mono
  core_step Fn.printf_core.b14_eval [cnt, prev, fits, Int.reduceLT]
  core_step Fn.printf_core.b15_eval []
  by_cases z : b = 0#8
  · apply Scan.Runs.mono (B' := 92 + N)
    have zero := byte.trans z
    core_step Fn.printf_core.b16_eval [ptr, cnt, prev, read, zero, z, narrow]
    exact dryNul f ret null bp df ctl
    omega
  · apply Scan.Runs.mono (B' := 92 + N)
    core_step Fn.printf_core.b16_eval [ptr, cnt, prev, read, byte, narrow, z]
    core_step Fn.printf_core.b17_eval []
    refine next z _ bp ptr ptr ?_ ?_ rfl df ctl
    · change (b.setWidth 64).setWidth 8 = b
      exact narrow b
    · change (0#32 + (BitVec.ofNat 64 n).setWidth 32).setWidth 64 = BitVec.ofNat 64 n
      rw [BitVec.zero_add, ext]
    omega
  omega

end ProvableZdr.Llama2c.Musl.Fmt.Print
