import ProvableZdr.Gate.Proof.Machine.Extra.ChildExecPipeEnds
import ProvableZdr.Gate.Proof.Machine.Extra.RunResources
import ProvableZdr.Gate.Proof.Machine.Extra
import ProvableZdr.Gate.Proof.Machine.Pid1Phase
import ProvableZdr.Gate.LinuxLemmas.ExternalPipe

namespace ProvableZdr.Gate.Proof.Extra.ChildTrack
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs

/-- Queue contents and the live output reader required at the exec target. -/
def PipeContents (src dst : PipeId) (req : ByteArray) (s : KernelState) : Prop :=
  s.external.pipeHasReader dst = true ∧ Llama2c.pipeBytes s src = (lines req).toList ∧
  Llama2c.pipeBytes s dst = []

/-- All four facts available at fork and needed during setup. -/
def PreparedAt (src dst : PipeId) (req : ByteArray) (s : KernelState) : Prop :=
  s.external.pipeHasWriter src = false ∧ PipeContents src dst req s

private theorem tables {s u : KernelState} {src dst req}
    (files : u.external.openFiles = s.external.openFiles) (pipes : u.external.pipes = s.external.pipes) :
    PreparedAt src dst req s → PreparedAt src dst req u := by
  simpa only [PreparedAt,PipeContents,KernelData.pipeHasWriter,KernelData.pipeHasReader,
    Llama2c.pipeBytes,KernelData.pipe?,files,pipes] using id

private theorem network_prepared {s u : KernelState} {id event es src dst req}
    (step : Engine.step P s (.network id event) = .next u es)
    (old : PreparedAt src dst req s) : PreparedAt src dst req u := by
  have pipes : u.external.pipes = s.external.pipes :=
    congrArg (fun v : EngineProjection.EngineSocketView => v.machine.external.pipes) (EngineProjection.network_view step)
  have view := Pid1View.network step
  obtain ⟨closed,reader,input,output⟩ := old
  refine ⟨?_,?_,?_,?_⟩
  · cases after : u.external.pipeHasWriter src with
    | false => rfl
    | true =>
      obtain ⟨id,f,found,kind,mode⟩ := ExecPipes.openFile_of_writer after
      obtain ⟨file,prior,same⟩ := view.back id f found
      cases same.eq_of_after (fun _ bad => by rw [kind] at bad; cases bad)
      rw [ExecPipes.writer_of_openFile prior kind mode] at closed
      contradiction
  · rcases ExecPipes.reader_cases reader with ⟨id,f,found,kind,mode⟩ | outside
    · obtain ⟨file,next,same⟩ := view.forth id f found
      cases same.eq (fun _ bad => by rw [kind] at bad; cases bad)
      exact ExecPipes.reader_of_openFile next kind mode
    · rw [LinuxLemmas.Pipe.pipeHasReader_split, Bool.or_eq_true]
      exact .inr (by simpa only [LinuxLemmas.Pipe.externalPipeReader,KernelData.pipe?,pipes] using outside)
  · simpa only [Llama2c.pipeBytes,KernelData.pipe?,pipes] using input
  · simpa only [Llama2c.pipeBytes,KernelData.pipe?,pipes] using output

def pipeCall : Decision → Prop
  | .reply _ | .resume _ _ => True
  | _ => False

/-- In a pre-exec setup interval, only replies and retries still need
call-specific pipe frames. CPU, scheduling and network steps keep all four facts. -/
theorem prepared_step {h s w d u es src dst req} (inv : Invariant installed h s w) (source : SourceFacts h s)
    (step : Engine.step P s d = .next u es)
    (call : pipeCall d →
      PreparedAt src dst req s → PreparedAt src dst req u) :
    PreparedAt src dst req s → PreparedAt src dst req u := by
  cases d with
  | run inputs =>
    have resources := (privconst% ProvableZdr.Gate.Proof.Machine.Extra.RunResources
      ProvableZdr.Gate.Proof.Extra.KernelStop.Resources.run) (KernelFrame.run source.machine step).edits
      (KernelStop.Resources.initial source.extra.stop source.extra.prefixRest.noStarting)
    exact tables resources.files resources.pipes
  | schedule id =>
    have stored := (KernelFrame.schedule source.machine step).stored.fields
    have files := congrArg KernelData.openFiles stored
    have pipes := congrArg KernelData.pipes stored
    exact tables files pipes
  | network id event => exact network_prepared step
  | trigger _ _ => exact (Pid1Phase.trigger inv source.machine step).elim
  | externalPipeEnd _ => external_pipe_end
  | reapExternal _ => exact (Pid1Phase.reapExternal inv source.machine step).elim
  | reply _ | resume _ _ => exact call trivial

/-- Only the actual reply or retry steps of this setup walk require a
handler-specific proof. Include the complete prefix so its caller can
use the invariants and monitor at that precise occurrence. -/
def SetupPipeCalls (pre : List Edge) (fork : Edge) (tail : List Edge) (tid : Tid)
    (p : AttemptChannels) (src dst : PipeId) (req : ByteArray) : Prop :=
  ∀ past e rest, tail = past ++ e :: rest →
    ∀ j k, Walk rules tid p fork.after past (.setup j) e.before →
    Changes tid (.setup j) e (.setup k) → Holds rules tid p (.setup k) e.after →
    pipeCall e.decision →
    Engine.step P e.before e.decision = .next e.after e.events →
    ∀ w, Invariant installed ((pre ++ [fork]) ++ past) e.before w →
    PreparedAt src dst req e.before → PreparedAt src dst req e.after

theorem prepared_walk {pre fork tail tid p ph s src dst req} (walk : Walk rules tid p fork.after tail ph s)
    {j} (setup : ph = .setup j) (anchor : PreparedAt src dst req fork.after)
    (atCut : ∀ past e rest, tail = past ++ e :: rest → ∃ w, Invariant installed ((pre ++ [fork]) ++ past) e.before w ∧ SourceFacts ((pre ++ [fork]) ++ past) e.before)
    (calls : SetupPipeCalls pre fork tail tid p src dst req) : PreparedAt src dst req s := by
  induction walk generalizing j with
  | born => exact anchor
  | @step tail a b e prev step changed held ih =>
    cases setup
    have fromSetup : ∃ k, a = .setup k := by
      cases a <;> first | exact ⟨_,rfl⟩ | cases changed
    obtain ⟨k,rfl⟩ := fromSetup
    have lift {past : List Edge} {z : Edge} {rest : List Edge} (split : tail = past ++ z :: rest) :
        tail ++ [e] = past ++ z :: (rest ++ [e]) := by simp [split,List.append_assoc]
    have before := ih rfl (fun past edge rest split => atCut past edge _ (lift split))
      (fun past edge rest split => calls past edge _ (lift split))
    obtain ⟨w,inv,source⟩ := atCut tail e [] rfl
    exact prepared_step inv source step
      (fun call => calls tail e [] rfl _ _ prev changed held call step w inv) before

end ProvableZdr.Gate.Proof.Extra.ChildTrack
