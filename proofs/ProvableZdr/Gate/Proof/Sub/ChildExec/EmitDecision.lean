import ProvableZdr.Gate.Proof.Sub.ExecIsolation.LaunchChild
import ProvableZdr.Gate.Proof.Sub.ExecIsolation.ExecPipes
import ProvableZdr.Gate.Proof.Sub.KfFields.SinkRun
import ProvableZdr.Gate.Proof.Sub.KfSigkill.FatalEdges

namespace ProvableZdr.Gate.Proof.Sub.ChildExec
open Spec Spec.Gate LinuxUser LinuxUserPrelude Sub.ExecIsolation

/-- A child instruction or reschedule cannot create a launch observation. Even a
synchronous trap or a signal delivery preserves the pipe queues and publishes no exit. -/
theorem emitting_child_decision {h s w d u es tid}
    (inv : Invariant installed h s w) (mi : MachineInv s) (gate : engineTurn s d = false)
    (actor : Proof.actor s d = some tid) (other : tid ≠ pid1) (step : Engine.step P s d = .next u es)
    (frame : ChildFrame ⟨s,d,u,es⟩) (emit : Emitting h s d) :
    (∃ answers, d = .reply answers) ∨ (∃ answers, d = .resume tid answers) := by
  have silent (noCall : (Edge.mk s d u es).call = none)
      (exits : KfSigkill.NoExits es) (queues : u.external.pipes = s.external.pipes) : False := by
    rw [Emitting,step] at emit
    apply emit
    apply child_noEmission inv.endpoint.monitor actor other gate frame.isolated.1 frame.isolated.2 exits
    · intro file id _ _
      rw [pipeBytes_same (s := s) (u := u) (pipe := id) (by rw [queues])]
      exact Nat.le_refl _
    · intro c seen
      rw [noCall] at seen
      contradiction
  cases d with
  | run i => exact (silent rfl (KfSigkill.run_noExits mi step) (Sub.KfFields.SinkRun.run_pipes mi step)).elim
  | schedule t =>
    apply False.elim <| silent rfl _ (Sub.KfFields.SinkRun.schedule_pipes mi step)
    rw [Extra.EngineReplay.scheduleEvents mi step]
    exact KfSigkill.NoExits.nil
  | reply answers => exact .inl ⟨answers, rfl⟩
  | resume t answers => cases Option.some.inj actor; exact .inr ⟨answers,rfl⟩
  | network | trigger | externalPipeEnd | reapExternal => simp [Proof.actor] at actor

end ProvableZdr.Gate.Proof.Sub.ChildExec
