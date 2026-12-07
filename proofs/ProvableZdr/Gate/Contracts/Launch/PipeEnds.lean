import ProvableZdr.Spec.Gate.Projection
import ProvableZdr.Gate.LinuxLemmas.Pipe
import LinuxUserProofs.Process.EngineProjection

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser Spec.Gate.ChildKernel

private theorem writer_test (f : OpenFile) (p : PipeId) :
    (match f.target.testPipe with
    | .is id => id == p && decide f.Writable
    | .isNot | .unknown => false) = (f.target == .pipe p && decide f.Writable) := by
  cases h : f.target <;> rfl

/-- The concrete projection retains all writers to the input pipe, including any
held only by PID 1. The EOF test therefore has the same value in either state. -/
private theorem kernel_writers (c : Child) (k : KernelData) (r : OpenFileId) (source sink : PipeId) :
    (projectKernel c k r source sink).pipeHasWriter source = k.pipeHasWriter source := by
  apply Bool.eq_iff_iff.mpr
  unfold KernelData.pipeHasWriter
  simp only [projectKernel, Std.TreeMap.toList_filter, List.any_eq_true, List.mem_filter]
  constructor
  · rintro ⟨item, ⟨held, _⟩, writer⟩
    exact ⟨item, held, writer⟩
  · rintro ⟨⟨id,f⟩, held, writer⟩
    refine ⟨(id,f), ⟨held, ?_⟩, writer⟩
    rw [Bool.or_eq_true]
    exact .inr ((writer_test f source).symm ▸ writer)

private theorem kernel_reader (c : Child) (k : KernelData) {r : OpenFileId} (source sink : PipeId)
    {f : OpenFile} (held : (r,f) ∈ k.openFiles.openFiles.toList)
    (holds : (f.target == .pipe sink && decide f.Readable) = true) :
    (projectKernel c k r source sink).pipeHasReader sink = true := by
  apply ProvableZdr.Gate.LinuxLemmas.Pipe.pipeHasReader_of_modeled
  unfold ProvableZdr.Gate.LinuxLemmas.Pipe.modeledPipeReader
  apply List.any_eq_true.mpr
  refine ⟨(r,f), ?_, ?_⟩
  · simp only [projectKernel, Std.TreeMap.toList_filter, List.mem_filter]
    exact ⟨held, by simp [Child.keepFile]⟩
  · change (match f.target.testPipe with
      | .is id => id == sink && decide f.Readable
      | .isNot | .unknown => false) = true
    have test : (match f.target.testPipe with
      | .is id => id == sink && decide f.Readable
      | .isNot | .unknown => false) = (f.target == .pipe sink && decide f.Readable) := by
      cases h : f.target <;> rfl
    exact test.trans holds

/-- The input's writer test agrees exactly across a successful exec projection.
The output retains a read end, even when only PID 1 had it in its fd table. -/
theorem project_exec_pipe_ends {joint start : KernelState} {tid : Tid} {source sink : PipeId}
    (projected : projectStart joint tid source sink = some start) :
    start.external.pipeHasWriter source = joint.external.pipeHasWriter source ∧
    start.external.pipeHasReader sink = true := by
  unfold projectStart at projected
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at projected
  obtain ⟨_, _, t, _, p, _, sp, _, fds, _, fs, _, ⟨r,f⟩, found, rfl⟩ := projected
  let c : Child := ⟨tid, t, p, sp, fds, fs⟩
  have holds := List.find?_some found
  have mem := List.mem_of_find?_eq_some found
  exact ⟨kernel_writers c joint.external r source sink, kernel_reader c joint.external source sink mem holds⟩

end ProvableZdr.Gate.Proof
