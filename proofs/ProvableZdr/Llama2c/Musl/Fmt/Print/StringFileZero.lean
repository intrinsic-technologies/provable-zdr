import ProvableZdr.Llama2c.Musl.Fmt.Scan.Step
import ProvableZdr.Llama2c.Musl.Fmt.Scan.File

namespace ProvableZdr.Llama2c.Musl.Fmt.Print
open X86 X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Scan

attribute [local irreducible] X86Proofs.memStore

/-- The first i stores of the vsnprintf FILE initializer. -/
def stringFileZero (m : KernelData) (f : BitVec 64) : Nat → KernelData
  | 0 => m
  | i+1 => memStore (stringFileZero m f i) (f+BitVec.ofNat 64 (8*i)) 0#64

theorem zeroFrame {m f i} (file : Region m f 232) (fit : i≤29) :
    KeptBytes m (stringFileZero m f i) [(f,232)] := by
  induction i with
  | zero => exact KeptBytes.refl .. 
  | succ i ih =>
    exact file.keptStore (ih (by omega)) (by simp) 0#64
      (a:=BitVec.ofNat 64 (8*i)) (by change ((8*i)%2^64)+8≤232 ∧ 0<8; omega)

theorem zeroWord {m f i} (file : Region m f 232) (fit : i≤29) (j : Nat) (covered : j<i) :
    memLoad (stringFileZero m f i) (f+BitVec.ofNat 64 (8*j)) 64=0#64 := by
  induction i with
  | zero => omega
  | succ i ih =>
    have prev := zeroFrame file (show i≤29 by omega)
    by_cases last : j=i
    · subst j
      exact memLoad_memStore_kernel code _ _ (by decide) (by decide) _ (prev.writable
        (file.writeAt (8*i) 8 (by omega) (by decide)))
    · have separated := file.apartAt (8*j) 8 (8*i) 8 (by omega) (by omega) (by decide) (by decide) (.inl (by omega))
      have low := (file.readAt (8*j) 8 (by omega) (by decide)).1
      exact (memLoad_memStore_apart_kernel _ 0#64 low (Apart.of_space' prev.space separated)).trans (ih (by omega) (by omega))

/-- The initial flags, mode and file descriptor use 32-bit fields, and
the remaining payload geometry uses whole words. -/
theorem zeroField {m f} (file : Region m f 232) (off width : Nat) (bound : off<232)
    (wordFit : 8*(off%8)+width≤64) (bytes : width%8=0) :
    memLoad (stringFileZero m f 29) (f+BitVec.ofNat 64 off) width=0 := by
  let j := off/8
  let lane := off%8
  have hj : j<29 := by unfold j; omega
  have split_ : 8*j+lane=off := Nat.div_add_mod off 8
  have addr : f+BitVec.ofNat 64 (8*j)+BitVec.ofNat 64 lane=f+BitVec.ofNat 64 off := by
    rw [BitVec.add_assoc,←BitVec.ofNat_add,split_]
  have x := extractLsb'_memLoad (stringFileZero m f 29) (f+BitVec.ofNat 64 (8*j)) (n:=64)
    (8*lane) width (by omega) bytes wordFit
  rw [zeroWord file (by decide) j hj] at x
  simpa [addr] using x.symm

end ProvableZdr.Llama2c.Musl.Fmt.Print
