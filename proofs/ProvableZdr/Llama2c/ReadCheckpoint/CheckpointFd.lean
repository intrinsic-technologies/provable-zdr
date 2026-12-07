import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointPath
import ProvableZdr.Llama2c.Musl.Stdio.OpenDescriptor

namespace ProvableZdr.Llama2c.ReadCheckpoint
open LinuxUser LinuxUserPrelude Composition Musl.Stdio

/-- At the first reader open, the three launch descriptors still occupy
    their entries and the process has no allocation at fd 3. -/
theorem checkpointFdAvailable {l ds H s} (slot : CheckpointSlot l ds H s)
    (kernel : Concrete.KernelFacts l s) (pipe : PipeFrame l s)
    (current : s.external.current = some l.tid) : OpenLookup.Available s.external 3 := by
  intro table selected
  obtain ⟨t, also, free⟩ := slot.freeFd
  obtain rfl := Option.some.inj (also.symm.trans selected)
  refine ⟨free 3 (by decide), ?_⟩
  · have present {i file} (found : descriptorFile? s l.tid i = some file) :
        (t.descriptors.get? i).isSome = true := by
      cases task : s.external.task? l.tid with
      | none => simp [descriptorFile?, task] at found
      | some task_ =>
        have selected' : s.external.fileTable? task_.fileTable = some t := by
          simpa [KernelData.currentFileTable?, KernelData.currentTask?, current, task] using also
        cases entry : t.descriptors.get? i with
        | none =>
          change t.descriptors[i]? = none at entry
          simp [descriptorFile?, task, selected', entry] at found
        | some _ => rfl
    intro i hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
    · exact present pipe.stdin
    · exact present pipe.stdout
    · exact present pipe.stderr

end ProvableZdr.Llama2c.ReadCheckpoint
