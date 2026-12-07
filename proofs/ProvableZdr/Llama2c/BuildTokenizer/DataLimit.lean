import ProvableZdr.Mallocng.Contracts
import ProvableZdr.Llama2c.Basic.Common

/-! The launch's `RLIMIT_DATA` soft limit, as the builder's walk keeps it.
Light on purpose: the builder's states cannot import the carry. -/

namespace ProvableZdr.Llama2c.BuildTokenizer
open X86Proofs LinuxUser LinuxUserProofs Mallocng

/-- The current process allows at least the 5 GiB data limit (`Llama2c.dataLimit`). -/
def TokDataLimit (m : KernelData) : Prop :=
  ∀ proc lim, m.currentProcess? = some proc → proc.limits[RLIMIT_DATA]? = some lim →
    5368709120 ≤ lim.soft.toNat

theorem TokDataLimit.ofProcess {m n : KernelData} (h : TokDataLimit m)
    (same : n.currentProcess? = m.currentProcess?) : TokDataLimit n :=
  fun proc lim selected limits => h proc lim (same ▸ selected) limits

theorem TokDataLimit.kept {m n : KernelData} {W : List Range} (h : TokDataLimit m) (fr : KeptBytes m n W) :
    TokDataLimit n := by
  obtain ⟨_,rfl⟩ := fr.eq; exact h

theorem TokDataLimit.heap {m n : KernelData} (h : TokDataLimit m) (frame : KernelKept m n) : TokDataLimit n :=
  h.ofProcess frame.currentProcess

end ProvableZdr.Llama2c.BuildTokenizer
