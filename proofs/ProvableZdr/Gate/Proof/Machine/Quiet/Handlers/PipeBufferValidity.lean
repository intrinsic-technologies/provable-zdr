import LinuxUser.KernelState

namespace ProvableZdr.Gate.Proof.ReadTail
open LinuxUser

/-- The per-buffer clause of `Pipe.valid`: every buffer of every pipe holds a byte and fits in its
page. -/
def PipeBuffersValid (k : KernelData) : Prop :=
  ∀ id p, k.pipe? id = some p → ∀ b ∈ p.buffers, b.bytes ≠ [] ∧ b.offset + b.bytes.length ≤ 4096

theorem PipeBuffersValid.congr {k u : KernelData} (pipes : u.pipes = k.pipes)
    (valid : PipeBuffersValid k) : PipeBuffersValid u := by
  intro id p found
  exact valid id p (by simpa only [KernelData.pipe?, pipes] using found)

end ProvableZdr.Gate.Proof.ReadTail
