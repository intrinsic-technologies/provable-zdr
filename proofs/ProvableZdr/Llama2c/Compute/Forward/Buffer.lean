import ProvableZdr.Llama2c.Basic.Common
import ProvableZdr.Spec.Llama2c.Basic

namespace ProvableZdr.Llama2c.Compute.Forward
open LinuxUser LinuxUserProofs X86.UserProcess

/-- A nonempty byte range at a natural offset in a buffer. -/
structure Fits (offset bytes capacity : Nat) : Prop where
  positive : 0 < bytes
  ending : offset + bytes ≤ capacity

theorem Fits.sub {o n cap off count} (a : Fits o n cap) (b : Fits off count n) :
    Fits (o+off) count cap := ⟨b.positive, by have := a.ending; have := b.ending; omega⟩

theorem Fits.read {o n cap m a} (slice : Fits o n cap) (buffer : Readable m a cap) :
    Readable m (a + BitVec.ofNat 64 o) n := by
  have inside := slice.ending
  have strict := slice.positive
  have atOffset := toNat_add_ofNat buffer.1 (by omega : o < cap)
  apply buffer.sub <;> omega

theorem Fits.write {o n cap m a cm} (slice : Fits o n cap) (buffer : Writable cm m a cap) :
    Writable cm m (a + BitVec.ofNat 64 o) n := by
  have inside := slice.ending
  have strict := slice.positive
  have atOffset := toNat_add_ofNat buffer.1 (by omega : o < cap)
  apply buffer.sub <;> omega

end ProvableZdr.Llama2c.Compute.Forward
