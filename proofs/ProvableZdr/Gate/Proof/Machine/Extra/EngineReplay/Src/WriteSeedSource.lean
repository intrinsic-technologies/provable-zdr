import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.WriteAllocation
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.WriteSeedWindow
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.WriteSeed
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.SrcPremises
import ProvableZdr.Gate.Proof.Sub.KfFields.SinkRun
import ProvableZdr.Gate.Proof.Machine.Extra.ChildExecPipeWalk
import ProvableZdr.Gate.LinuxLemmas.ExternalPipe

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs
open Extra.ChildTrack Sub.KfFields Pid1Prov

/-- A removed pipe also satisfies this property. The setup description establishes its
presence at the final exec, even when an intervening close releases other pipes. -/
def UnusedSink (s : KernelState) (id : PipeId) : Prop :=
  ∀ p, s.external.pipe? id = some p → p.buffers = [] ∧ p.cachedPages = 0

theorem unusedOfTables {s u : KernelState} {id} (held : UnusedSink s id)
    (eq : u.external.pipes = s.external.pipes) : UnusedSink u id :=
  fun p row => held p (by simpa only [KernelData.pipe?,eq] using row)

private theorem unusedStep {h s w d u es id} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (step : Engine.step P s d = .next u es) (held : UnusedSink s id)
    (calls : pipeCall d → UnusedSink u id) :
    UnusedSink u id := by
  cases d with
  | run x => exact unusedOfTables held (SinkRun.run_pipes src.machine step)
  | schedule tid => exact unusedOfTables held (SinkRun.schedule_pipes src.machine step)
  | network sid packet => exact unusedOfTables held (congrArg (fun v : EngineProjection.EngineSocketView =>
      v.machine.external.pipes) (EngineProjection.network_view step))
  | trigger _ _ => exact (Pid1Phase.trigger inv src.machine step).elim
  | externalPipeEnd _ => external_pipe_end
  | reapExternal _ => exact (Pid1Phase.reapExternal inv src.machine step).elim
  | reply _ | resume _ _ => exact calls trivial

theorem seededAtExec {h s u answers es tid p} (src : SourceFacts h s)
    (held : Holds rules tid p (.setup 3) s) (hit : executed ⟨s,.reply answers,u,es⟩ tid = true)
    (step : Engine.step P s (.reply answers) = .next u es)
    (stdout : descriptorFile? u tid 1 = some (Llama2c.pipeFile p.output 1))
    (unused : UnusedSink s p.output) :
    ∃ row, u.external.pipe? p.output = some row ∧ row.buffers = [] ∧ row.cachedPages = 0 := by
  have same := sinkRowAcrossExec src.machine held hit step stdout rfl
  obtain ⟨pending,_,_,_,_⟩ := pending_at_exec src.machine hit
  have actual := (privconst% ProvableZdr.Gate.Proof.Machine.ExtraDefs
    ProvableZdr.Gate.Proof.Extra.resume_of_pending) pending
  obtain ⟨_,_,_,_,fd,_⟩ := held.2 _ actual
  unfold descriptorFile? at fd
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at fd
  obtain ⟨_,_,_,_,entry,_,file⟩ := fd
  have present : (s.external.pipe? p.output).isSome = true := src.extra.stop.files entry.openFileId _ file
  obtain ⟨row,atRow⟩ := Option.isSome_iff_exists.mp present
  exact ⟨row,same.trans atRow,unused row atRow⟩

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
