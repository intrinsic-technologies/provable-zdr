import ProvableZdr.Gate.Contracts.Launch.ChildPremises

namespace ProvableZdr.Gate.Proof.ChildPremises
open Spec Spec.Gate LinuxUser

/-- In the attempt edges preceding the parent's read, trace the nonempty
pipe back to its first child write. The frame obligation applies only to
edges before a first write, so later consumption needs no monotonicity. -/
theorem first_marker_write_before_read {tid : Tid} {status : PipeId}
    (edges : List Edge) (nonempty : Nat → Prop) (emptyAtStart : ¬ nonempty 0)
    (readable : nonempty edges.length)
    (source : ∀ (i : Nat) (e : Edge), edges[i]? = some e → ¬ nonempty i → nonempty (i+1) →
      Contracts.Attempt.preExecObservation tid status e = some .markerWritten) :
    ∃ (i : Nat) (e : Edge), edges[i]? = some e ∧
      Contracts.Attempt.preExecObservation tid status e = some .markerWritten ∧
      ∀ j < i, ∀ x, edges[j]? = some x →
        Contracts.Attempt.preExecObservation tid status x ≠ some .markerWritten := by
  classical
  let W (i : Nat) := ∃ e, edges[i]? = some e ∧
    Contracts.Attempt.preExecObservation tid status e = some .markerWritten
  have scan (n : Nat) (bound : n ≤ edges.length) :
      (∃ i, W i ∧ ∀ j < i, ¬ W j) ∨
      (¬ nonempty n ∧ ∀ j < n, ¬ W j) := by
    induction n with
    | zero => exact Or.inr ⟨emptyAtStart,by omega⟩
    | succ n ih =>
      rcases ih (by omega) with done | ⟨empty,earlier⟩
      · exact Or.inl done
      · by_cases wrote : W n
        · exact Or.inl ⟨n,wrote,earlier⟩
        · have lt : n < edges.length := by omega
          refine Or.inr ⟨fun occupied => wrote ⟨edges[n],by simp [lt],
            source n _ (by simp [lt]) empty occupied⟩,?_⟩
          intro j hj
          by_cases eq : j = n
          · exact eq ▸ wrote
          · exact earlier j (by omega)
  obtain ⟨i,⟨e,atIndex,observed⟩,first⟩ | ⟨empty,_⟩ := scan _ (Nat.le_refl _)
  · exact ⟨i,e,atIndex,observed,fun j hj x found seen => first j hj ⟨x,found,seen⟩⟩
  · exact (empty readable).elim

/-- Specialize the indexed trace argument to the recorded byte in the
actual pipe buffers at each cut before PID 1 reads. -/
theorem first_marker_write_of_status_peek {tid : Tid} {status : PipeId}
    (edges : List Edge) (cut : Nat → KernelState) (byte : UInt8)
    (fresh : Llama2c.pipeBytes (cut 0) status = [])
    {pipe : Pipe} (atRead : (cut edges.length).external.pipe? status = some pipe)
    (peek : pipe.peek 1 = [byte])
    (writer : ∀ (i : Nat) (e : Edge), edges[i]? = some e →
      byte ∉ Llama2c.pipeBytes (cut i) status →
      byte ∈ Llama2c.pipeBytes (cut (i+1)) status →
      Contracts.Attempt.preExecObservation tid status e = some .markerWritten) :
    ∃ (i : Nat) (e : Edge), edges[i]? = some e ∧
      Contracts.Attempt.preExecObservation tid status e = some .markerWritten ∧
      ∀ j < i, ∀ x, edges[j]? = some x →
        Contracts.Attempt.preExecObservation tid status x ≠ some .markerWritten := by
  apply first_marker_write_before_read edges (fun i => byte ∈ Llama2c.pipeBytes (cut i) status)
    (by simp [fresh]) _ writer
  simp only [Llama2c.pipeBytes,atRead,Option.map_some,Option.getD_some]
  apply List.mem_of_mem_take (i := 1)
  change byte ∈ pipe.peek 1
  simp [peek]

end ProvableZdr.Gate.Proof.ChildPremises
