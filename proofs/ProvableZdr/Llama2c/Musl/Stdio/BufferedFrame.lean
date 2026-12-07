import ProvableZdr.Llama2c.Musl.Stdio.PipeInv
import ProvableZdr.Llama2c.Basic.Common

namespace ProvableZdr.Llama2c.Musl.Stdio
open X86Proofs LinuxUser LinuxUserProofs Composition

/-- A caller write may change backing pages while preserving a nonempty
    FILE window. A null empty window requires no read permission. -/
theorem BufferedBytes.afterWrites {m n xs W} (bytes : BufferedBytes m xs) (frame : KeptBytes m n W)
    (pos : field n stdin 8 64 = field m stdin 8 64)
    (last : field n stdin 16 64 = field m stdin 16 64)
    (apart : ∀ i < xs.length, ∀ w ∈ W, Apart m (field m stdin 8 64 + BitVec.ofNat 64 i) 1 w.1 w.2) :
    BufferedBytes n xs := by
  refine ⟨by rw [pos,last,bytes.extent], ?_, ?_⟩
  · intro nonempty
    rw [pos]
    exact frame.readable (bytes.readable nonempty)
  · intro i hi
    have rd := bytes.readable (by intro empty; simp [empty] at hi)
    have addr := toNat_add_ofNat rd.1 hi
    rw [pos]
    exact (frame.load (n := 8) (by rw [addr]; have := rd.1; omega) (apart i hi)).trans (bytes.bytes i hi)

/-- The queued part of the same suffix is unaffected by backing-only writes. -/
theorem PipeInputWindow.afterWrites {l s t remaining W} (input : PipeInputWindow l s remaining)
    (frame : KeptBytes s.external t.external W)
    (pos : field t.external stdin 8 64 = field s.external stdin 8 64)
    (last : field t.external stdin 16 64 = field s.external stdin 16 64)
    (apart : ∀ i, (field s.external stdin 8 64).toNat+i < (field s.external stdin 16 64).toNat →
      ∀ w ∈ W, Apart s.external (field s.external stdin 8 64 + BitVec.ofNat 64 i) 1 w.1 w.2) :
    PipeInputWindow l t remaining := by
  obtain ⟨xs,bytes,suffix⟩ := input
  refine ⟨xs, bytes.afterWrites frame pos last (fun i hi => apart i (by rw [bytes.extent]; omega)), ?_⟩
  obtain ⟨backing,eqn⟩ := frame.eq
  have pipe : t.external.pipe? l.ports.source = s.external.pipe? l.ports.source := by
    rw [eqn]
    rfl
  simpa only [Spec.Llama2c.pipeBytes,pipe] using suffix

end ProvableZdr.Llama2c.Musl.Stdio
