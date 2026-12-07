import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay

/-! Transport of `NextSource.output`, the stdout pipe relation between the joint and the
standalone machine, across steps that keep the pipe and its readers. -/

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay
open Spec Spec.Gate LinuxUser LinuxUserProofs.EngineProjection

/-- The stdout pipes have the same chunk layout and page cache, and each still has a reader. -/
def SinkPair (sink : PipeId) (j s : KernelState) : Prop :=
  ∃ p q, j.external.pipe? sink = some p ∧ s.external.pipe? soloPorts.sink = some q ∧
    p.buffers = q.buffers ∧ p.cachedPages = q.cachedPages ∧
    j.external.pipeHasReader sink = true ∧ s.external.pipeHasReader soloPorts.sink = true

/-- A joint step that keeps the stdout pipe and its reader count keeps the relation. -/
theorem SinkPair.joint {sink : PipeId} {j u s : KernelState} (pair : SinkPair sink j s)
    (pipe : u.external.pipe? sink = j.external.pipe? sink)
    (reader : u.external.pipeHasReader sink = j.external.pipeHasReader sink) : SinkPair sink u s := by
  obtain ⟨p,q,jp,sq,buffers,cache,jr,sr⟩ := pair
  exact ⟨p,q,pipe.trans jp,sq,buffers,cache,reader.trans jr,sr⟩

/-- A standalone step that keeps the stdout pipe and its reader count keeps the relation. -/
theorem SinkPair.solo {sink : PipeId} {j s v : KernelState} (pair : SinkPair sink j s)
    (pipe : v.external.pipe? soloPorts.sink = s.external.pipe? soloPorts.sink)
    (reader : v.external.pipeHasReader soloPorts.sink = s.external.pipeHasReader soloPorts.sink) :
    SinkPair sink j v := by
  obtain ⟨p,q,jp,sq,buffers,cache,jr,sr⟩ := pair
  exact ⟨p,q,jp,pipe.trans sq,buffers,cache,jr,reader.trans sr⟩

/-- The pipe table and the open file descriptions determine a pipe and its reader count (a
reader is a modeled open description or a read end held outside the model, on the pipe row). -/
theorem SinkPair.jointTables {sink : PipeId} {j u s : KernelState} (pair : SinkPair sink j s)
    (pipes : u.external.pipes = j.external.pipes) (files : u.external.openFiles = j.external.openFiles) :
    SinkPair sink u s :=
  pair.joint (by simp only [KernelData.pipe?,pipes]) (by simp only [KernelData.pipeHasReader,KernelData.pipe?,files,pipes])

theorem SinkPair.soloTables {sink : PipeId} {j s v : KernelState} (pair : SinkPair sink j s)
    (pipes : v.external.pipes = s.external.pipes) (files : v.external.openFiles = s.external.openFiles) :
    SinkPair sink j v :=
  pair.solo (by simp only [KernelData.pipe?,pipes]) (by simp only [KernelData.pipeHasReader,KernelData.pipe?,files,pipes])

/-- The engine's view of the joint machine includes the pipes and their reader counts. -/
theorem SinkPair.jointView {sink : PipeId} {j u s : KernelState} (pair : SinkPair sink j s)
    (view : engineSocketView u = engineSocketView j) : SinkPair sink u s :=
  pair.joint (congrArg (fun v : EngineSocketView => v.machine.external.pipe? sink) view)
    (congrArg (fun v : EngineSocketView => v.reader sink) view)

/-- The relation held at a source whose engine row has no exit work. -/
theorem NextSource.sinkPair {run : ChildRun} {past : List Edge} {j s : KernelState} {t : Task}
    (source : NextSource run past j s) (found : j.external.task? run.tid = some t)
    (live : t.exitWork = none) : SinkPair run.sink j s :=
  source.output t found live

end ProvableZdr.Gate.Proof.Extra.EngineReplay
