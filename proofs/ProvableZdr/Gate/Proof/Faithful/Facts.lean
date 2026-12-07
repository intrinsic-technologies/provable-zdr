import ProvableZdr.Gate.Contracts.Attempt
import ProvableZdr.Gate.Contracts.Launch.ChildOutcome
import ProvableZdr.Gate.Contracts.Launch.ExecFiles
import ProvableZdr.Gate.Contracts.Launch.ExecReply
import ProvableZdr.Gate.Contracts.Launch.ExecReturn
import ProvableZdr.Gate.Contracts.Launch.IssuedStatus
import ProvableZdr.Gate.Contracts.Launch.MarkerControl
import ProvableZdr.Gate.Proof.FaithfulFacts
import ProvableZdr.Gate.Proof.Machine.Defs
import ProvableZdr.Gate.Proof.Machine.Child
import ProvableZdr.Gate.Proof.Faithful.AttemptBoundaries

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUserPrelude

structure Inputs where
  kw : ByteArray
  keys : Keys
  rest : List Frame
  weights : ByteArray
  reqs : List Frame
  req : ByteArray

/-- The inherited Linux pipe descriptions and queued bytes at exec. -/
structure ExecPipes (a : Inputs) (run : ChildRun) (joint : KernelState) : Prop where
  descriptions : ∀ fd f p, fd < 2 → descriptorFile? joint run.tid fd = some f → f.target = .pipe p →
    f = Llama2c.pipeFile (if fd = 0 then run.source else run.sink) (BitVec.ofNat 32 fd)
  closed : joint.external.pipeHasWriter run.source = false
  reader : LinuxLemmas.Pipe.modeledPipeReader joint.external run.sink = true
  input : Llama2c.pipeBytes joint run.source = (lines a.req).toList
  output : Llama2c.pipeBytes joint run.sink = []

structure ExecPipeEvidence (a : Inputs) (run : ChildRun) (joint : KernelState) : Prop where
  child : run.tid ≠ pid1
  engine : childExecutable joint run.tid = some 4
  inputFile : descriptorFile? joint run.tid 0 =
    some (Llama2c.pipeFile run.source 0)
  outputFile : descriptorFile? joint run.tid 1 =
    some (Llama2c.pipeFile run.sink 1)
  closed : joint.external.pipeHasWriter run.source = false
  reader : LinuxLemmas.Pipe.modeledPipeReader joint.external run.sink = true
  input : Llama2c.pipeBytes joint run.source = (lines a.req).toList
  output : Llama2c.pipeBytes joint run.sink = []

namespace Facts

/-- The child descriptor table and the concrete pipe queues at its successful exec. -/
theorem exec_pipes {e : Edge} {a : Inputs} {run : ChildRun}
    (mi : MachineInv e.after) (stdio : ExecStdio e) (hit : executed e run.tid = true)
    (evidence : ExecPipeEvidence a run e.after) :
    ExecPipes a run e.after := by
  refine ⟨?_, evidence.closed, evidence.reader, evidence.input, evidence.output⟩
  intro fd file pipe bound found target
  have zero : fd = 0 ∨ fd = 1 := by
    cases fd with
    | zero => exact .inl rfl
    | succ fd =>
      cases fd with
      | zero => exact .inr rfl
      | succ fd =>
        have lt : fd + 2 < 2 := by
          simpa [Nat.succ_eq_add_one, Nat.add_assoc] using bound
        exact (Nat.not_lt_of_ge (Nat.le_add_left 2 fd) lt).elim
  rcases zero with rfl | rfl
  · have eqf : file = Llama2c.pipeFile run.source 0 :=
      Option.some.inj (found.symm.trans evidence.inputFile)
    simpa using eqf
  · have eqf : file = Llama2c.pipeFile run.sink 1 :=
      Option.some.inj (found.symm.trans evidence.outputFile)
    simpa using eqf


/-- Inode-7 checkpoint bytes and launch metadata at one reached state. -/
theorem checkpoint_file_data {h s} (reached : Reached installed h s)
    (mi : MachineInv s) (tid : Tid) (body : List UInt8)
    (cwd : ∃ t fs, s.external.task? tid = some t ∧
      s.external.fsContext? t.fsContext = some fs ∧ fs.currentDirectory = 0)
    (created : ∃ md, s.external.fileSystem.metadata.get? 7 = some md ∧
      md.fileSystemType = some .tmpfs ∧
      md.maxBytes = .known (.exact Llama2c.maxLfsFileSize))
    (data : ∃ pages, s.external.fileSystem.contents.get? 7 = some (.known body.length pages) ∧
      (∀ i < BackingStore.pageCount body.length, (pages.get? i).isSome = true) ∧
      FileContents.read (.known body.length pages) s.external.backing 0 body.length = some body) :
    (∃ t fs, s.external.task? tid = some t ∧
      s.external.fsContext? t.fsContext = some fs ∧ fs.currentDirectory = 0) ∧
    (∃ md, s.external.fileSystem.metadata.get? 7 = some md ∧
      md.fileSystemType = some .tmpfs ∧
      md.maxBytes = .known (.exact Llama2c.maxLfsFileSize)) ∧
    (∃ pages, s.external.fileSystem.contents.get? 7 = some (.known body.length pages) ∧
      (∀ i < BackingStore.pageCount body.length, (pages.get? i).isSome = true) ∧
      FileContents.read (.known body.length pages) s.external.backing 0 body.length = some body) := ⟨cwd, created, data⟩

/-- The loader/ELF commit and the post-exec working directory. -/
theorem committed_image {e : Edge} {tid : Tid} {r : Syscalls.Result}
    {l : LinuxUser.Loader.Launch} {a : Inputs} {run : ChildRun}
    (same : run.tid = tid) (stdio : ExecStdio e)
    (mi : MachineInv e.before) (handler : ExecHandler e tid r)
    (returned : Engine.completeSyscall P e.before tid r = .next e.after e.events)
    (image : ∃ ch prior t proc, CommittedImage r tid l ch prior t proc)
    (cwd : ∃ t fs, e.after.external.task? tid = some t ∧
      e.after.external.fsContext? t.fsContext = some fs ∧ fs.currentDirectory = 0)
    (evidence : ExecPipeEvidence a run e.after) :
    (∃ ch prior t proc, CommittedImage r tid l ch prior t proc) ∧
    (∃ t fs, e.after.external.task? tid = some t ∧
      e.after.external.fsContext? t.fsContext = some fs ∧ fs.currentDirectory = 0) ∧
    ExecPipeEvidence a run e.after := ⟨image, cwd, evidence⟩

/-- Marker-history components at the measured status suffix. The launch-site
proof supplies the five concrete trace components at this use site. -/
theorem marker_status_components {after : KernelState} {suffix : List Edge}
    {tid : Tid} {status : PipeId} {byte : UInt8}
    (fresh : Llama2c.pipeBytes after status = [])
    (peek : ∃ upto pipe, upto ≤ suffix.length ∧
      (MarkerHistory.stateAt after suffix upto).external.pipe? status = some pipe ∧
      pipe.peek 1 = [byte])
    (writer : ∀ i e, suffix[i]? = some e →
      byte ∉ Llama2c.pipeBytes (MarkerHistory.stateAt after suffix i) status →
      byte ∈ Llama2c.pipeBytes (MarkerHistory.stateAt after suffix (i + 1)) status →
      Contracts.Attempt.preExecObservation tid status e = some .markerWritten)
    (reporter : ∀ i e, suffix[i]? = some e →
      (MarkerHistory.outsideReporter (MarkerHistory.stateAt after suffix i) tid ∨
        executed e tid = true) →
      MarkerHistory.outsideReporter (MarkerHistory.stateAt after suffix (i + 1)) tid)
    (beforeReporter : ∀ i e, suffix[i]? = some e →
      Contracts.Attempt.preExecObservation tid status e = some .markerWritten →
      ¬ MarkerHistory.outsideReporter (MarkerHistory.stateAt after suffix i) tid) :
    MarkerHistory.StatusRead after suffix tid status byte := by
  exact ⟨fresh, peek, writer, reporter, beforeReporter⟩

/-- Child control and lifetime at the fork cut used by the marker proof.

The lifetime accumulator is determined from an empty prefix and the absence
of an earlier successful parent fork.  Keeping those facts at this cut avoids
asserting the false global claim that every reached state is child-free. -/
theorem child_exec_lifetime {base prior s}
    (reached : Reached installed (base ++ prior) s)
    (mi : MachineInv s)
    (start : AttemptBeginNoChild base)
    (noFork : AttemptPriorForksFail prior) :
    outstandingChild (base ++ prior) = none := by
  exact ChildPremises.outstanding_none_before_fork base prior start noFork

/-- The child reporter suffix follows the measured block route. -/
theorem reporter_continuation {tid : Tid} {status : PipeId} {suffix : List Edge}
    (route : MarkerHistory.ReporterContinuation tid status suffix) :
    MarkerHistory.ReporterContinuation tid status suffix := route

end Facts
end ProvableZdr.Gate.Proof
