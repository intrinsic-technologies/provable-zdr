import ProvableZdr.Gate.Proof.Machine.Extra.ChildMarkerLifetime
import ProvableZdr.Gate.Proof.Machine.Extra.ChildTrackExit

namespace ProvableZdr.Gate.Proof.Extra.ChildTrack
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs CallSetup

/-- The actual execve entry belongs to the selected incarnation, after its third
successful dup. The saved measured return point excludes a pending dup reply. -/
theorem record_at_exec {h s w u es tid answers} (inv : Invariant installed h s w)
    (mi : MachineInv s) (old : ChildTrack rules h s) (hit : executed ⟨s,.reply answers,u,es⟩ tid = true) :
    RecordedPhase h s tid (.setup 3) := by
  obtain ⟨call,_,nr,other,gate⟩ := pending_at_exec mi hit
  obtain ⟨pre,f,tail,p,ph,cut,birth,live,walk⟩ :=
    incarnation old inv.endpoint.refined.lifetime.domain other (Option.get_mem call.present)
  obtain ⟨j,rfl⟩ := setup_of_pending walk.last call (n := 59) nr (by decide) (by decide) gate
  have dup := dupNumber_of_other_pending call (mi.childCalls.gate.pending tid other call gate) (by rw [nr]; decide)
  obtain ⟨rfl,_,_⟩ := pending_post .exec rfl walk.last dup call (by rw [nr]; rfl)
  exact ⟨pre,f,tail,p,cut,birth,live,walk⟩

/-- A task that already has exit work is in the engine exit phase even
when the installed executable is still visible. -/
def afterExec (u : KernelState) (tid : Tid) : Phase :=
  match u.external.task? tid with
  | none => .retired
  | some task => match task.phase with
    | .exiting _ => .engineExit
    | _ => .engine

/-- A successful exec advances the actual incarnation at its third dup stage.
The classified witness can be used by the next exit stage even while the image
is visible. Only a surviving, non-exiting task needs an image lookup. -/
theorem record_exec_reply {h s w u es tid answers} (inv : Invariant installed h s w)
    (mi : MachineInv s) (old : ChildTrack rules h s) (hit : executed ⟨s,.reply answers,u,es⟩ tid = true)
    (outside : Outside u tid) (step : Engine.step P s (.reply answers) = .next u es) :
    RecordedPhase (h ++ [⟨s,.reply answers,u,es⟩]) u tid (afterExec u tid) := by
  have record := record_at_exec inv mi old hit
  obtain ⟨call,_,_,other,_⟩ := pending_at_exec mi hit
  cases found : u.external.task? tid with
  | none =>
    simp only [afterExec,found]
    exact record.reply other call.selected step found (fun _ _ => retired_of_absent found)
  | some task =>
    by_cases exiting : ∃ work, task.phase = .exiting work
    · obtain ⟨work,phase⟩ := exiting
      have kept := record.exitReply (cause := .engineExit) trivial other call.selected step ⟨rfl,hit⟩
        (.inr ⟨task,work,found,phase⟩)
      simpa only [afterExec,afterExit,found,phase,Option.isSome_some,ite_true] using kept
    · have engine := (outside task found).resolve_right exiting
      have live : afterExec u tid = .engine := by
        cases phase : task.phase <;> first
          | solve | simp only [afterExec,found,phase]
          | exact (exiting ⟨_,phase⟩).elim
      rw [live]
      exact record.reply other call.selected step ⟨rfl,hit⟩
        (fun _ _ => ⟨⟨engine,fun gate => (gate engine).elim⟩,engine⟩)

end ProvableZdr.Gate.Proof.Extra.ChildTrack
