import ProvableZdr.Gate.Proof.Machine.Quiet.RestPeerResponse
import ProvableZdr.Gate.Proof.Machine.Extra.Wait4NativeHandlers
import ProvableZdr.Gate.Proof.Machine.Extra.Wait4HistoryEdges

namespace ProvableZdr.Gate.Proof.QuietRest.Uncovered
open Spec Spec.Gate LinuxUser LinuxUserProofs

/-- An accepted reply whose observed caller is never PID 1 has a peer current.
The other reply branches would require PID 1 to be exiting or starting. -/
theorem peer_reply_off {h s u es answers} (src : SourceFacts h s)
    (step : Engine.step P s (.reply answers) = .next u es)
    (peer : ∀ c, (Edge.mk s (.reply answers) u es).call = some c → c.tid ≠ pid1) :
    s.external.current ≠ some pid1 := by
  intro on
  cases KernelFrame.reply src.machine step with
  | @syscall tid call r pending ran done_ =>
    obtain rfl : tid = pid1 := Option.some.inj (call.selected.symm.trans on)
    have seen : ∃ c, (Edge.mk s (.reply answers) u es).call = some c ∧ c.tid = pid1 := by
      simp only [Edge.call, on, pending, bind, Option.bind, pure]
      exact ⟨_, rfl, rfl⟩
    obtain ⟨c, atCall, who⟩ := seen
    exact peer c atCall who
  | exit r current found phase =>
    cases Option.some.inj (current.symm.trans on)
    have good := (src.machine.pid1.settled _ found).phase
    rw [phase] at good
    exact good.elim
  | start _ found phase => exact (src.extra.prefixRest.noStarting _ _ _ _ found phase).elim

/-- A peer reply keeps the saved parent phase and cannot switch the processor to PID 1. -/
theorem peer_reply_parent {h s w u es answers} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (off : s.external.current ≠ some pid1) (step : Engine.step P s (.reply answers) = .next u es) :
    u.external.current ≠ some pid1 ∧
      (u.external.task? pid1).map Task.phase = (s.external.task? pid1).map Task.phase := by
  constructor
  · intro on
    have impossible (frame : Coverage.Kept s.external u.external) := off (frame.selected on)
    cases KernelFrame.reply src.machine step with
    | syscall call r pending ran done_ _ kept ready noRestore =>
      exact impossible (kept.trans (Coverage.Kept.complete ready noRestore done_))
    | exit r selected found phase ran done_ =>
      obtain ⟨⟨kept,ready,noRestore⟩,_⟩ := Pid1Phase.exit_kept inv src.machine selected found phase ran
      exact impossible (kept.trans (Coverage.Kept.complete ready noRestore done_))
    | start _ found phase => exact (src.extra.prefixRest.noStarting _ _ _ _ found phase).elim
  · let handlers : Extra.KernelStop.Wait4Handler.All := Extra.KernelStop.Wait4Handler.native_handlers
    exact (privconst% ProvableZdr.Gate.Proof.Machine.Extra.Wait4HistoryEdges
      ProvableZdr.Gate.Proof.Extra.KernelStop.peer_reply_phase) handlers inv src
      (Extra.KernelStop.wait4_history_of_handlers handlers inv src).1 off step

private theorem dormant_context {s : KernelState} (off : s.external.current ≠ some pid1) :
    Control.scrubContext s = ((s.external.task? pid1).map Task.phase).bind
      (fun phase => match phase with | .parked ctx => some ctx | _ => none) := by
  cases found : s.external.task? pid1 with
  | none => simp [Control.scrubContext, found, bind, Option.bind]
  | some t =>
    cases phase : t.phase <;>
      simp [Control.scrubContext, found, phase, off, bind, Option.bind, guard, pure, failure, Alternative.failure]

theorem peer_reply_context {h s w u es answers} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (off : s.external.current ≠ some pid1) (step : Engine.step P s (.reply answers) = .next u es) :
    Control.scrubContext u = Control.scrubContext s := by
  obtain ⟨inactive, phase⟩ := peer_reply_parent inv src off step
  rw [dormant_context inactive, phase, dormant_context off]

end ProvableZdr.Gate.Proof.QuietRest.Uncovered
