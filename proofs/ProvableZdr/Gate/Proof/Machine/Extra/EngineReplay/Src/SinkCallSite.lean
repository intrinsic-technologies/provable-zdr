import ProvableZdr.Gate.TraceProofs.ChildReplySite

/-! # One kernel at a pending engine call, with its stdout row

The definitions shared by the stdout-row frame (`replyKeepsSinkRow`) and its two site suppliers
(`jointSinkSite`, `soloSinkSite`). -/

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserPrelude LinuxUserProofs
open LinuxUser.Syscalls LinuxUserProofs.EngineProjection LinuxUserProofs.VM

/-- The stdout row of one kernel: the pipe with its queue layout, and a description reading it. -/
def SinkRow (sink : PipeId) (row : LinuxUser.Pipe) (k : KernelData) : Prop :=
  k.pipe? sink = some row ∧ k.pipeHasReader sink = true

/-- One kernel at the engine's pending call, with the descriptor facts the frame reads: every
descriptor of the engine is a pipe end or a regular file, and descriptors 0, 3 and 4 (the ones the
engine may read from or close) are off the stdout pipe. -/
structure SinkCallSite (k : KernelState) (tid : Tid) (t : Task) (e : SyscallEntry) (sink : PipeId) :
    Prop where
  pending : StartupCall.Pending k tid t e
  call : EngineEntryFacts e
  plain : ∀ fd f, descriptorFile? k tid fd = some f →
    (∃ p, f.target = .pipe p) ∨ ∃ i, f.target = .file i
  off : ∀ fd ∈ ([0,3,4] : List Nat), ∀ f, descriptorFile? k tid fd = some f → f.target ≠ .pipe sink

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
