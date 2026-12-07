import ProvableZdr.Llama2c.Main.Mode.Memory
import ProvableZdr.Mallocng.Launch

namespace ProvableZdr.Llama2c.Main.BuildTokenizerSampler
open X86 X86Proofs LinuxUser LinuxUserProofs Mallocng

private theorem linkedMode (t : Mode.Test) : ∀ j : Fin (t.bytes++[0]).length,
    romLoad (t.literal.toNat+j.val) 8 = ((t.bytes++[0]).get j).toBitVec := by
  cases t <;> decide +kernel

theorem modeLiterals {m} (image : RodataAtLaunch m) (t : Mode.Test) :
    CString m t.literal t.bytes := by
  have lo : 0x413000≤t.literal.toNat := by cases t <;> decide +kernel
  have hi : t.literal.toNat+(t.bytes.length+1)≤0x415de8 := by cases t <;> decide +kernel
  have read := image.access _ _ lo hi
  refine ⟨by cases t <;> decide +kernel,read,?_⟩
  intro i member
  have fit : i<t.bytes.length+1 := by simpa using member
  have addr := toNat_add_ofNat read.1 fit
  rw [image.load _ 8 (by rw [addr]; omega) (by rw [addr]; change _+1≤_; omega),addr]
  exact linkedMode t ⟨i,member⟩

end ProvableZdr.Llama2c.Main.BuildTokenizerSampler
