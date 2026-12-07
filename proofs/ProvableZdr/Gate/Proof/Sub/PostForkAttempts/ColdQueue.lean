import ProvableZdr.Gate.Proof.Sub.PostForkAttempts.PrefixEntry
import ProvableZdr.Gate.Proof.Sub.KfSigkill.FatalPipeGrowth
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.CurrentImage

namespace ProvableZdr.Gate.Proof.Sub.PostForkAttempts
open Spec Spec.Gate LinuxUser LinuxUserPrelude Pid1OpenSites.Launch

/-- An engine that can issue or resume a call must have a started, uncut
projection in the current attempt. -/
def NoAwakeEngine (s : KernelState) : Prop :=
  ∀ tid task, tid ≠ pid1 → s.external.task? tid = some task → task.exitWork = none →
    (∀ ctx, task.phase ≠ .parked ctx) → childExecutable s tid ≠ some 4

theorem noAwakeAt {h s w i q tid} (inv : Invariant installed h s w) (active : Active h i q)
    (child : q.child = some tid)
    (cold : deadlinePrefix tid (attemptEdges (history h) q) ≠ none ∨
      ∀ x ∈ attemptEdges (history h) q, executed x tid = false) : NoAwakeEngine s := by
  intro a t other found live awake image
  obtain ⟨j,q0,run,joint,_,_,_,_,own,rec,cur,_⟩ :=
    inv.sourceFacts.extra.replay.locateAwake other found live image awake
  cases Option.some.inj (cur.1.symm.trans active.1)
  cases Option.some.inj (rec.attempt.symm.trans active.2)
  cases Option.some.inj ((projectionTid rec.projection).symm.trans child)
  rcases cold with cut | noExec
  · exact cut (own ▸ cur.2.2)
  · obtain ⟨x,mem,ex⟩ := Extra.EngineReplay.exec_mem_of_projection rec.projection rec.started
    simp [noExec x mem] at ex

private theorem numbers {h s w} (inv : Invariant installed h s w) (cold : NoAwakeEngine s) :
    Quiet.Handlers.WaitCallNumbers s := by
  intro tid task entry wait found phase
  by_cases parent : tid = pid1
  · exact Quiet.Handlers.WaitCallNumber.of_parent
      ((inv.sourceFacts.extra.stop.blocked tid task entry wait found phase (.inl parent)).2.2.2 parent)
  · have gate := cold tid task parent found (by simp [Task.exitWork,phase]) (by simp [phase])
    exact Quiet.Handlers.WaitCallNumber.of_child
      ((inv.sourceFacts.extra.stop.blocked tid task entry wait found phase (.inr gate)).2.2.1 parent)

private theorem gateCaller {z : Edge} {c : Call} (cold : NoAwakeEngine z.before) (seen : z.call = some c) (other : c.tid ≠ pid1) :
    childExecutable z.before c.tid ≠ some 4 := by
  rcases Contracts.Attempt.call_cases seen with ⟨a,dec,_⟩ | ⟨a,dec⟩
  · obtain ⟨ref,_⟩ := Contracts.Attempt.call_reply dec seen
    obtain ⟨_,found,phase⟩ := pendingSyscall_lookup ref
    exact cold _ _ other found (by simp [Task.exitWork,phase]) (by simp [phase])
  · obtain ⟨who,t,en,wait,found,phase,_⟩ := Contracts.Attempt.call_resume dec seen
    exact cold _ _ other (who ▸ found) (by simp [Task.exitWork,phase]) (by simp [phase])

/-- With no engine able to issue a transfer, an empty output queue stays
empty. A child write may fill the distinct marker pipe. -/
theorem coldQueueEmpty {h z w v i q tid id} (inv : Invariant installed h z.before w)
    (after : Invariant installed (h ++ [z]) z.after v) (active : Active h i q) (child : q.child = some tid)
    (out : q.pipes[1]? = some id) (step : Engine.step P z.before z.decision = .next z.after z.events)
    (cold : NoAwakeEngine z.before) (empty : Llama2c.pipeBytes z.before id = []) :
    Llama2c.pipeBytes z.after id = [] := by
  apply Classical.byContradiction
  intro filled
  obtain ⟨byte,mem⟩ := List.exists_mem_of_ne_nil _ filled
  obtain ⟨c,f,call,write,file,target,_⟩ := KfSigkill.FatalPipeGrowth.growth_at z inv inv.machineInv
    (numbers inv cold) step id byte (by simp [empty]) mem
  by_cases parent : c.tid = pid1
  · have allowed := ((after.edges z (by simp)).permitted c call).1
    have one := write.resolve_right (fun vec => by simp [parent,vec] at allowed)
    exact KfFields.SinkMonitor.no_pipe_write after.endpoint.monitor active.1 active.2 child call parent one file target
  · obtain ⟨_,_,gate⟩ := PhaseWindows.child_pipe_write call parent write after.endpoint.channels.channel
      after.endpoint.monitor active.1 active.2 file target
    have status := (gate (gateCaller cold call parent)).1
    obtain ⟨ip,op,sp,shape,_,_,different⟩ := readPipeSnapshot inv active child
    rw [←Array.getElem?_toList,shape] at out status
    exact different ((Option.some.inj status).trans (Option.some.inj out).symm)

end ProvableZdr.Gate.Proof.Sub.PostForkAttempts
