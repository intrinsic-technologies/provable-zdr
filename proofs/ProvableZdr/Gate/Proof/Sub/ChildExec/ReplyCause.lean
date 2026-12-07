import ProvableZdr.Gate.Proof.Sub.ChildExec.ReplyQueues
import ProvableZdr.Gate.Proof.Sub.ChildExec.EmitCause
import ProvableZdr.Gate.Proof.Sub.KfSigkill.EvHandlers
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.SignalEvents

namespace ProvableZdr.Gate.Proof.Sub.ChildExec
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs
open Sub.ExecIsolation Sub.KfFields

/-- The only emitting pending gate-child syscalls are the reporter's scalar
write and a successful publication by exit_group. Exec, including loader death,
does neither on its own edge. -/
theorem emitting_pending_call {h s w u answers es tid r} (inv : Invariant installed h s w)
    (mi : MachineInv s) (call : KernelData.PendingSyscall s.external tid)
    (pending : s.external.pendingSyscall? tid = some call) (other : tid ≠ pid1)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r)
    (kernel : KernelFrame.Stored r.kernel u.external) (events : es = r.events)
    (step : Engine.step P s (.reply answers) = .next u es) (gate : engineTurn s (.reply answers) = false)
    (frame : ChildFrame ⟨s,.reply answers,u,es⟩) (emit : Emitting h s (.reply answers)) :
    ((Engine.syscallNumber call.entry.context).toNat = 1 ∧ ∃ f id, descriptorFile? s tid 1 = some f ∧
      f.target = .pipe id ∧ (Llama2c.pipeBytes s id).length < (Llama2c.pipeBytes u id).length) ∨
    ((Engine.syscallNumber call.entry.context).toNat = 231 ∧ ∃ pid status, Event.exit pid status ∈ es) := by
  have outside : childExecutable s tid ≠ some 4 := by simpa [engineTurn,actor,call.selected,childExecutable,other] using gate
  have allowed := (mi.childCalls.gate.pending _ other call outside).allowed
  rcases child_emit_cause inv mi gate call.selected other step frame emit with published | grew
  · right
    refine ⟨?_,published⟩
    apply Classical.byContradiction
    intro ordinary
    obtain ⟨pid,st,event⟩ := published
    exact KfSigkill.handlerExitFree call inv mi pending ordinary ran pid st (events ▸ event)
  · left
    refine ⟨?_,grew⟩
    apply Classical.byContradiction
    intro nonwrite
    obtain ⟨f,id,fd,target,growth⟩ := grew
    have samePipes := congrArg KernelData.pipes kernel.fields
    have pipes : u.external.pipes = r.kernel.pipes := samePipes
    have keep := (nonwrite_keeps_queue id allowed nonwrite ran).then_pipes pipes
    rcases keep with same | gone
    · change (Llama2c.pipeBytes u id) = (Llama2c.pipeBytes s id) at same
      rw [same] at growth
      exact (Nat.lt_irrefl _) growth
    · rw [pipeBytes_gone (u := u) (pipe := id) gone] at growth
      exact Nat.not_lt_zero _ growth

end ProvableZdr.Gate.Proof.Sub.ChildExec
