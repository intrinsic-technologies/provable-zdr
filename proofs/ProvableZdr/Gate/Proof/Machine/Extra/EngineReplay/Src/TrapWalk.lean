import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.ExitReply

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserProofs

private theorem stagedSource {run past j solo t work}
    (row : j.external.task? run.tid = some t) (phase : t.phase = .exiting work)
    (staged : (solo.external.task? run.tid).bind Task.exitWork = some work)
    (equal : run.steps.flatMap Edge.events = past.flatMap Edge.events) : NextSource run past j solo := by
  have atWork {other} (found : j.external.task? run.tid = some other) : other.phase = .exiting work :=
    Option.some.inj (row.symm.trans found) ▸ phase
  constructor
  · intro other found live
    simp [Task.exitWork,atWork found] at live
  · intro other found active
    rw [atWork found] at active
    rcases active with nope | ⟨_,nope⟩ | ⟨_,nope⟩ <;> contradiction
  · intro pending
    obtain ⟨found,ph,_⟩ := Contracts.Attempt.ref_task pending
    rw [atWork found] at ph
    contradiction
  · intro other entry found waits
    rw [atWork found] at waits
    rcases waits with ⟨_,eq⟩ | ⟨_,eq⟩ <;> contradiction
  · intro other cause found ph
    rw [atWork found] at ph
    contradiction
  · intro other found user
    rw [atWork found] at user
    rcases user with nope | ⟨_,nope⟩ <;> cases nope
  · intro other w found ph
    cases Task.Phase.exiting.inj ((atWork found).symm.trans ph)
    exact .inl staged
  · intro last status _ paid
    have len := congrArg List.length (equal.trans paid)
    simp at len
  · intro other found live
    simp [Task.exitWork,atWork found] at live
  · intro other found live
    simp [Task.exitWork,atWork found] at live

/-- Extend the current record across a matched fatal run. Staged cleanup
keeps equal event histories. Immediate solo retirement pays the joint exit. -/
theorem engineTrapWalk {run joint loaded past j s i u v fault soloEvents t work}
    (pre : ProjectionPrefix run joint loaded run.steps past s)
    (live : ∀ e ∈ past, Ladder.exitStatus? e.events = none)
    (current : j.external.current = some run.tid) (engine : childExecutable j run.tid = some 4)
    (clear : NoChildNotification ⟨j,.run i,u,[.trap run.tid fault]⟩)
    (js : Engine.step P j (.run i) = .next u [.trap run.tid fault])
    (ss : Engine.step P s (.run i) = .next v soloEvents)
    (same : SameChildStep run.tid run.sink soloPorts.sink ⟨j,.run i,u,[.trap run.tid fault]⟩ ⟨s,.run i,v,soloEvents⟩)
    (row : u.external.task? run.tid = some t) (phase : t.phase = .exiting work)
    (result : (soloEvents = [.trap run.tid fault] ∧ (v.external.task? run.tid).bind Task.exitWork = some work) ∨
      (soloEvents = [.trap run.tid fault,.exit run.tid.toProcessId work.status] ∧
        ((u.external.process? t.process).bind (·.groupExit)).getD work.status = work.status ∧
        ExitReady u run.tid t work run.sink)) :
    let e : Edge := ⟨j,.run i,u,[.trap run.tid fault]⟩
    let chosen := run.steps ++ [e]
    let history := past ++ [⟨s,.run i,v,soloEvents⟩]
    ProjectionPrefix {run with steps := chosen} joint loaded chosen history v ∧
      NextSource {run with steps := chosen} history u v := by
  intro e chosen history
  have selected : ChildSink.selected run.tid e = true := by simp [e,ChildSink.selected,current]
  have old := pre.ledger.toExitLedger.live live
  have paired := EdgeMatch.paired (seen := past.flatMap Edge.events) (j := e) ss same
  have walk := pre.advance live clear selected js paired same.2.2.2.2.1
  rcases result with ⟨rfl,staged⟩ | ⟨rfl,committed,ready⟩
  · have w := walk (.equal rfl)
    exact ⟨⟨w.history,w.sink,w.ledger,w.ends⟩,stagedSource row phase staged (by simp [chosen,e,history,old])⟩
  · have ran : RanEngine run.tid chosen := by
      refine ⟨e,by simp [chosen],i,rfl,?_,?_⟩
      · exact current
      · simpa [e,KernelData.currentSpace?,KernelData.currentTask?,current,childExecutable] using engine
    have pending : PendingWork run.tid u work.status := by simp [PendingWork,row,Task.exitWork,phase]
    have w := walk (.early work.status rfl ran (by simp) pending)
    exact ⟨⟨w.history,w.sink,w.ledger,w.ends⟩,
      paidSource (last := e) clear.2 row phase (by simp [chosen]) (by simp [history,chosen,e,old])
        rfl committed ready⟩

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
