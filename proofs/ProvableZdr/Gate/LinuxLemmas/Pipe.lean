import LinuxUser.KernelState

/-! # Pipe read ends held outside the model (lean-x86)

In lean-x86, a pipe carries `Pipe.externalReaders` (the read-only descriptions
held by processes outside the model), and `KernelData.pipeHasReader s id` holds when either a
modeled open-file description is open for reading or `externalReaders` is nonzero.

This module defines `modeledPipeReader` (a modeled read-end description on pipe `id`) and proves:
- `pipeHasReader_of_modeled`: a modeled reader implies `pipeHasReader`;
- `pipeHasReader_eq_modeled`: on any pipe with `externalReaders = 0` (such as every `pipe2` pipe
  created by the gate), `pipeHasReader` agrees with `modeledPipeReader`. -/

namespace ProvableZdr.Gate.LinuxLemmas.Pipe

open LinuxUser

/-- The earlier `pipeHasReader`: a modeled open-file description on pipe `id` open for reading. -/
def modeledPipeReader (s : KernelData) (id : PipeId) : Bool :=
  s.openFiles.openFiles.toList.any fun (_, openFile) => match openFile.target.testPipe with
    | .is pipe => pipe == id && decide openFile.Readable
    | .isNot | .unknown => false

/-- Pipe `id` exists and has a read end held outside the model. -/
def externalPipeReader (s : KernelData) (id : PipeId) : Bool :=
  (s.pipe? id).any (·.externalReaders != 0)

theorem pipeHasReader_split (s : KernelData) (id : PipeId) :
    s.pipeHasReader id = (modeledPipeReader s id || externalPipeReader s id) := rfl

theorem pipeHasReader_of_modeled {s : KernelData} {id : PipeId}
    (reader : modeledPipeReader s id = true) : s.pipeHasReader id = true := by
  rw [pipeHasReader_split, reader, Bool.true_or]

theorem pipeHasReader_eq_modeled {s : KernelData} {id : PipeId}
    (inside : externalPipeReader s id = false) : s.pipeHasReader id = modeledPipeReader s id := by
  rw [pipeHasReader_split, inside, Bool.or_false]

theorem externalPipeReader_of_zero {s : KernelData} {id : PipeId}
    (zero : ∀ q, s.pipe? id = some q → q.externalReaders = 0) : externalPipeReader s id = false := by
  unfold externalPipeReader
  cases h : s.pipe? id with
  | none => rfl
  | some q => simp [zero q h]

/-- The old test's witness form: a held, readable description on the pipe is a reader. -/
theorem pipeHasReader_of_mem {s : KernelData} {id : PipeId} {r : OpenFileId} {f : OpenFile}
    (held : (r, f) ∈ s.openFiles.openFiles.toList) (target : f.target = .pipe id)
    (readable : f.Readable) : s.pipeHasReader id = true := by
  apply pipeHasReader_of_modeled
  apply List.any_eq_true.mpr
  refine ⟨(r, f), held, ?_⟩
  simp [target, readable, OpenTarget.testPipe]

end ProvableZdr.Gate.LinuxLemmas.Pipe
