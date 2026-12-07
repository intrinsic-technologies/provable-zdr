import ProvableZdr.Llama2c.Basic.Common
import ProvableZdr.Llama2c.Musl.Fn.CString

namespace ProvableZdr.Llama2c.Main
open X86 X86.UserProcess X86Proofs LinuxUser LinuxUserProofs

/-- A string and its terminator are preserved when every tracked write lies
outside the string's full readable span in an injective address space. -/
theorem keptString {m n : KernelData} {a : BitVec 64} {bs : List UInt8} {writes : List Range}
    (c : CString m a bs) (inj : AllInjective m) (fr : KeptBytes m n writes)
    (apart : ∀ w ∈ writes, w.1.toNat+w.2 ≤ Memory.userLimit ∧ NumDisjoint (a,bs.length+1) w) : CString n a bs := by
  refine ⟨c.1,fr.readable c.2.1,fun i hi => Eq.trans ?_ (c.2.2 i hi)⟩
  have fits : i < bs.length+1 := by simpa using hi
  have addr := toNat_add_ofNat c.2.1.1 fits
  apply fr.load_disj inj
  · rw [addr]; have := c.2.1.1; omega
  intro w hw
  obtain ⟨lo,sep⟩ := apart w hw
  refine ⟨lo,?_⟩
  unfold NumDisjoint at *
  dsimp only at *
  rw [addr]
  omega

end ProvableZdr.Llama2c.Main
