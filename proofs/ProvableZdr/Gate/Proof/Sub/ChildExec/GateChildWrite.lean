import ProvableZdr.Gate.Proof.Sub.ChildExec.ReporterWrite
import ProvableZdr.Gate.Proof.Sub.ExecIsolation.LaunchChild
import ProvableZdr.Gate.Proof.Sub.ExecIsolation.SetupCloses
import ProvableZdr.Gate.Proof.Sub.KfSigkill.FatalWriter

namespace ProvableZdr.Gate.Proof.Sub.ChildExec
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs Extra Extra.ChildTrack Sub.ExecIsolation

/-- The active attempt owns the status pipe saved at this live child's fork. -/
private theorem statusSlot {h s w pre f tail tid p i q} (inv : Invariant installed h s w)
    (cut : h = pre ++ f :: tail) (birth : Birth pre f tid p)
    (live : ∀ k ≤ tail.length, outstandingChild ((pre ++ [f]) ++ tail.take k) = some tid)
    (active : (monAt installed h).active = some i) (row : (monAt installed h).attempts[i]? = some q) :
    q.pipes[2]? = some p.status := by
  have short : h = (pre ++ [f]) ++ tail := by simp [cut]
  obtain ⟨q',here,_,slot⟩ := window_attempt_pipes_len birth (fun pipes => pipes[2]? = some p.status) (by
    intro q0 atFork
    obtain ⟨q1,_,record,_,_,_,status⟩ := birth.2.2.2.2.1
    cases Option.some.inj (atFork.2.symm.trans record)
    exact status) tail.length tail rfl (short ▸ inv) live
  rw [← short] at here
  cases Option.some.inj (here.1.symm.trans active)
  cases Option.some.inj (here.2.symm.trans row)
  exact slot

private theorem scalar {entry : SyscallEntry} {c : Call} (measured : ChildWrapperEntry entry)
    (number : c.nr = (Engine.syscallNumber entry.context).toNat) (writes : c.nr = 1 ∨ c.nr = 20) :
    (Engine.syscallNumber entry.context).toNat = 1 := by
  rcases writes with write | vector
  · exact number.symm.trans write
  · have allowed := measured.allowed
    rw [← number,vector] at allowed
    exact (by decide : 20 ∉ childGateNumbers) allowed |>.elim

/-- Identify the open file the accepted edge actually uses. Replies look up the
saved fd, and retries borrow the open-file reference pinned by their pipe wait. -/
theorem gateChildWrite_at {h s w u d es c i q} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (mi : MachineInv s) (turn : engineTurn s d = false) (other : c.tid ≠ pid1)
    (step : Engine.step P s d = .next u es) (seen : (Edge.mk s d u es).call = some c)
    (writes : c.nr = 1 ∨ c.nr = 20) (active : (monAt installed h).active = some i)
    (row : (monAt installed h).attempts[i]? = some q) :
    ∃ f p, (Edge.mk s d u es).callFile c = some f ∧ f.target = .pipe p ∧
      q.pipes[2]? = some p ∧ c.args.arg3 = 1 := by
  have act := call_actor seen
  have gate : childExecutable s c.tid ≠ some 4 := by
    simpa [engineTurn,act,other,childExecutable] using turn
  obtain ⟨t,found⟩ := actor_task mi act step
  obtain ⟨pre,f,tail,p,ph,cut,birth,live,walk⟩ :=
    incarnation src.extra.childTrack inv.endpoint.refined.lifetime.domain other found
  have slot := statusSlot inv cut birth live active row
  suffices actual : (Edge.mk s d u es).callFile c = some (Llama2c.pipeFile p.status 1) ∧ c.args.arg3 = 1 by
    exact ⟨_,p.status,actual.1,rfl,slot,actual.2⟩
  cases d with
  | reply ans =>
    obtain ⟨call,_,nr,args,_⟩ := Contracts.Attempt.call_reply rfl seen
    have measured := mi.childCalls.gate.pending _ other call gate
    have operands := reporterWrite inv src other gate cut birth live walk measured (scalar measured nr writes)
      ((privconst% ProvableZdr.Gate.Proof.Machine.ExtraDefs ProvableZdr.Gate.Proof.Extra.resume_of_pending) call)
    refine ⟨?_,args ▸ operands.2.1⟩
    change descriptorFile? s c.tid (c.args.arg1.setWidth 32).toNat = _
    rw [args,operands.1]
    exact operands.2.2
  | resume tid ans =>
    obtain ⟨who,task,ent,wait,hit,blocked,nr,args,_⟩ := Contracts.Attempt.call_resume rfl seen
    subst tid
    have measured := mi.childCalls.gate.waiting _ _ _ other hit (.inl ⟨wait,blocked⟩) gate
    have n := scalar measured nr writes
    have operands := reporterWrite inv src other gate cut birth live walk measured n (by simp [taskResume?,hit,blocked])
    refine ⟨?_,args ▸ operands.2.1⟩
    rcases walk.last.1.2 gate _ _ _ hit blocked with ⟨_,pause,_⟩ | ⟨_,_,file,named,rfl⟩
    · rw [pause] at n; contradiction
    · have opened := KfSigkill.openFile_of_descriptor named operands.2.2
      simpa [Edge.callFile,hit,Task.heldWait,blocked,Wait.references] using opened
  | _ => simp [Edge.call] at seen

theorem gateChildMarker : GateChildMarker := by
  intro h s u w d es c i q inv mi turn other step seen writes active row _
  exact gateChildWrite_at inv inv.sourceFacts mi turn other step seen writes active row

end ProvableZdr.Gate.Proof.Sub.ChildExec
