import ProvableZdr.Gate.Proof.Sub.ChildExec.EmitDecision
import ProvableZdr.Gate.Proof.Sub.ChildExec.NotifyParent
import ProvableZdr.Gate.Proof.Machine.Quiet.Handlers.PipeExit
import ProvableZdr.Gate.Proof.Sub.KfSigkill.EvDeparted
import ProvableZdr.Gate.Proof.Sub.KfSigkill.ExitPublication
import ProvableZdr.Gate.Proof.Sub.KfSigkill.KillReply
import ProvableZdr.Gate.LinuxLemmas.UserMemory

namespace ProvableZdr.Gate.Proof.Sub.ChildExec
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls LinuxUserProofs LinuxUserProofs.VM
open KfSigkill Contracts.Reply.HandlerEvents Quiet.Handlers Sub.ExecIsolation Sub.PhaseWindows

/-- Lifting an `Except` into `SysM` emits nothing (lean-x86 lifts the release's
`releaseDeparted` this way before `setReleased`). -/
private theorem liftEv {α : Type} (e : Except Stop α) : EvSafe (liftM e : SysM α) := by
  cases e with
  | error err => rintro _ _ _ ⟨⟩
  | ok a => rintro _ _ _ ⟨⟩ old; exact old

private theorem early_events (work : Task.ExitWork) (stage : work.stage ≠ .notify) :
    EvSafe (advanceExit work) := by
  apply EvSafe.growing
  unfold Exit.advance
  cases st : work.stage with
  | notify => exact (stage st).elim
  | cleanup | release =>
    repeat' first
      | with_reducible exact EvSafe.keeps (EvCleanup.cleanup _ _ _)
      | with_reducible exact EvDeparted.setReleased _
      | with_reducible exact liftEv _
      | with_reducible refine EvSafe.lift _ _ (fun _ _ => EvDeparted.setReleased _)
      | unfold writeUser32
      | unfold_writeUserScalar
      | unfold LinuxUser.Syscalls.failStore
      | ev_walk
      | ev_step

/-- Dropping a pipe row on release can only shorten the observable queue. -/
private theorem sub_length {s u : KernelState} (sub : PipesSub s.external u.external) (id : PipeId) :
    (Llama2c.pipeBytes u id).length ≤ (Llama2c.pipeBytes s id).length := by
  cases row : u.external.pipes[id]? with
  | none => rw [pipeBytes_gone (by exact row)]; exact Nat.zero_le _
  | some p =>
    rw [pipeBytes_same (show u.external.pipes.get? id = s.external.pipes.get? id from row.trans (sub id p row).symm)]
    exact Nat.le_refl _

/-- A child exit-stage reply can emit only at notification, where PID 1 has
exactly the retained state required by the launch contract. -/
theorem exit_stage_keeps_parent {h s w u answers r tid task work es} (inv : Invariant installed h s w)
    (mi : MachineInv s) (other : tid ≠ pid1) (current : s.external.current = some tid)
    (found : s.external.task? tid = some task) (phase : task.phase = .exiting work)
    (ran : runOutcome s.external answers (advanceExit work) (Engine.cpuInfo P) = .ok r)
    (finished : Engine.completeSyscall P s tid r = .next u es) (step : Engine.step P s (.reply answers) = .next u es)
    (gate : engineTurn s (.reply answers) = false) (frame : ChildFrame ⟨s,.reply answers,u,es⟩)
    (emit : Emitting h s (.reply answers)) : Pid1Kept s u := by
  by_cases notify : work.stage = .notify
  · exact notify_keeps_parent inv mi other current found phase notify ran finished
  obtain ⟨last,body,kernel,events⟩ := (privconst% ProvableZdr.Gate.Proof.Sub.KfSigkill.ExitPublication
    ProvableZdr.Gate.Proof.KfSigkill.ExitPub.runOutcome_events) ran
  obtain ⟨after,ev,_⟩ := completeSyscall_exits (KfSigkill.stage_exits ran) finished
  have sub := PipeExit.Rows.advanceExit s.external work (ctx := {kernel := s.external, answers, cpu := Engine.cpuInfo P})
    (PipesSub.refl s.external) body
  have sub' : PipesSub s.external u.external := by rw [after,kernel]; exact sub
  rw [Emitting,step] at emit
  apply False.elim <| emit <| child_noEmission inv.endpoint.monitor current other gate frame.isolated.1 frame.isolated.2 _ _ _
  · rw [ev,events]
    exact early_events work notify body NoExits.nil
  · exact fun _ id _ _ => sub_length sub' id
  · intro c seen
    obtain ⟨call,_,_,_,_⟩ := Contracts.Attempt.call_reply rfl seen
    have same := Option.some.inj (call.selected.symm.trans current)
    obtain ⟨_,hit,pending⟩ := pendingSyscall_lookup call
    subst tid
    cases Option.some.inj (found.symm.trans hit)
    cases phase.symm.trans pending

end ProvableZdr.Gate.Proof.Sub.ChildExec
