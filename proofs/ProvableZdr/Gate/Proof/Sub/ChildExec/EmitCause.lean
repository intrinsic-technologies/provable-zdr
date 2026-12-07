import ProvableZdr.Gate.Proof.Sub.ChildExec.EmitDecision
import ProvableZdr.Gate.Proof.Sub.ChildExec.GateChildWrite
import ProvableZdr.Gate.Proof.Sub.KfSigkill.ResumeOuter

namespace ProvableZdr.Gate.Proof.Sub.ChildExec
open Spec Spec.Gate LinuxUser LinuxUserPrelude Sub.ExecIsolation

/-- The selected pre-exec child's calls leave the request monitor unchanged.
A write is attributed to the saved reporter channel of this attempt. -/
theorem childCallQuiet {h s w u d es tid} (inv : Invariant installed h s w) (mi : MachineInv s)
    (gate : engineTurn s d = false) (act : actor s d = some tid) (other : tid ≠ pid1)
    (step : Engine.step P s d = .next u es) (c : Call) (seen : (Edge.mk s d u es).call = some c) :
    ChildCallQuiet h ⟨s,d,u,es⟩ c := by
  have who : c.tid = tid := Option.some.inj ((call_actor seen).symm.trans act)
  subst tid
  have outside : childExecutable s c.tid ≠ some 4 := by simpa [engineTurn,call_actor seen,other,childExecutable] using gate
  have allowed : c.nr ∈ childGateNumbers := by
    cases d with
    | reply ans =>
      obtain ⟨ref,_,nr,_,_⟩ := Contracts.Attempt.call_reply rfl seen
      rw [nr]
      exact (mi.childCalls.gate.pending _ other ref outside).allowed
    | resume t ans =>
      obtain ⟨who,task,entry,wait,hit,blocked,nr,_,_⟩ := Contracts.Attempt.call_resume rfl seen
      subst t
      rw [nr]
      exact (mi.childCalls.gate.waiting _ _ _ other hit (.inl ⟨wait,blocked⟩) outside).allowed
    | _ => simp [Edge.call] at seen
  obtain ⟨t,found⟩ := actor_task mi act step
  obtain ⟨i,q,active,row,child⟩ := active_child inv other found
  refine ⟨?_,?_,i,q,active,row,child,fun writes => gateChildWrite_at inv inv.sourceFacts mi gate other step seen writes active row⟩
  all_goals intro bad; rw [bad] at allowed; exact absurd allowed (by decide)

/-- The two observations available on an emitting pre-exec child edge are a
published exit status and a length increase on the pipe currently at stdout. -/
theorem child_emit_cause {h s w u d es tid} (inv : Invariant installed h s w) (mi : MachineInv s)
    (gate : engineTurn s d = false) (act : actor s d = some tid) (other : tid ≠ pid1)
    (step : Engine.step P s d = .next u es) (frame : ChildFrame ⟨s,d,u,es⟩) (emit : Emitting h s d) :
    (∃ pid status, Event.exit pid status ∈ es) ∨ ∃ f id, descriptorFile? s tid 1 = some f ∧
      f.target = .pipe id ∧ (Llama2c.pipeBytes s id).length < (Llama2c.pipeBytes u id).length := by
  apply Classical.byContradiction
  intro no
  rw [not_or] at no
  rw [Emitting,step] at emit
  apply emit <| child_noEmission inv.endpoint.monitor act other gate frame.isolated.1 frame.isolated.2
    (fun pid st event => no.1 ⟨pid,st,event⟩) _ (childCallQuiet inv mi gate act other step)
  exact fun f id fd target => Nat.le_of_not_gt fun grows => no.2 ⟨f,id,fd,target,grows⟩

/-- A retry publishes no exit. Any emitting retry would have grown the pipe
that the source child names through descriptor 1. -/
theorem child_resume_emit_stdout {h s w u es tid answers} (inv : Invariant installed h s w) (mi : MachineInv s)
    (gate : engineTurn s (.resume tid answers) = false) (other : tid ≠ pid1)
    (step : Engine.step P s (.resume tid answers) = .next u es) (frame : ChildFrame ⟨s,.resume tid answers,u,es⟩)
    (emit : Emitting h s (.resume tid answers)) : ∃ f id, descriptorFile? s tid 1 = some f ∧ f.target = .pipe id ∧
      (Llama2c.pipeBytes s id).length < (Llama2c.pipeBytes u id).length := by
  obtain ⟨_,facts⟩ := mi.procs
  obtain ⟨_,quiet⟩ := KfSigkill.resume_kill mi (fun t hit => facts.leaders tid t hit) step
  exact (child_emit_cause inv mi gate rfl other step frame emit).resolve_left fun ⟨pid,st,event⟩ => quiet pid st event

end ProvableZdr.Gate.Proof.Sub.ChildExec
