import ProvableZdr.Llama2c.Musl.Fmt.Print.Delimiter

namespace ProvableZdr.Llama2c.Musl.Fmt.Print
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Scan

attribute [local irreducible] X86Proofs.memStore

private theorem positiveBudget : ∀ n l : Fin 32,
    (BitVec.ofNat 64 l).toInt < (cbwSpec 64 (0x7fffffff#32 - (BitVec.ofNat 64 n).setWidth 32)).toInt := by
  decide +kernel

/-- Dry pass count check for a release literal (possibly empty). The byte
count and the preceding literal are each smaller than 32 here. Block 10
reads the saved NULL FILE and skips the output call. -/
theorem dryCount {c B m v p q N Q} (f : CoreFrame c B m) (null : word c.args 7 = 0#64)
    (n l : Fin 32) (bp : v[5].get 64 = B + 320#64) (start : v[14].get 64 = p)
    (ptr : v[12].get 64 = q) (bx : v[3].get 64 = q) (distance : q - p = BitVec.ofNat 64 l)
    (cnt : v[8].get 64 = BitVec.ofNat 64 n) (limit : v[9].get 64 = 0x7fffffff#64)
    (next : ∀ (w : Regs) m', CoreFrame c B m' → w[5].get 64 = B + 320#64 → w[3].get 64 = q →
      w[8].get 64 = BitVec.ofNat 64 n → w[12].get 64 = BitVec.ofNat 64 l →
      w[15].get 64 = BitVec.ofNat 64 l → w[22] = v[22] → savedControls w = savedControls v →
      Scan.Runs N (block 12 Fn.printf_core.b12 w m') Q) :
    Scan.Runs (32 + N) (block 9 Fn.printf_core.b9 v m) Q := by
  have fr := f.region
  have hs := f.kept.space
  have budget := positiveBudget n l
  have extend : ((BitVec.ofNat 64 l).setWidth 32).setWidth 64 = BitVec.ofNat 64 l := by
    have all : ∀ x : Fin 32, ((BitVec.ofNat 64 x).setWidth 32).setWidth 64 = BitVec.ofNat 64 x := by decide +kernel
    exact all l
  apply Scan.Runs.mono
  core_step Fn.printf_core.b9_eval [bp, start, ptr, distance, cnt, limit, fr.wrL, budget]
  core_step Fn.printf_core.b10_eval [bp, fr.rdL, fr.skipL, f.file, null]
  apply next
  · exact f.store32 128#64 (by decide) _
  · exact bp
  · exact bx
  · exact cnt
  · rfl
  · exact extend
  · rfl
  · rfl
  omega

end ProvableZdr.Llama2c.Musl.Fmt.Print
