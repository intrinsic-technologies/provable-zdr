import ProvableZdr.Gate.Proof.Sub.PostForkAttempts.ExitQueue
import ProvableZdr.Gate.Proof.Sub.PostForkAttempts.ColdQueue
import ProvableZdr.Gate.Proof.Sub.ChildExec.ExecPath

namespace ProvableZdr.Gate.Proof.Sub.PostForkAttempts
open Spec Spec.Gate LinuxUser Pid1OpenSites.Launch

private theorem finishedTurn {h w} {z : Edge} {tid id} (inv : Invariant installed h z.before w)
    (step : Engine.step P z.before z.decision = .next z.after z.events)
    (actor : z.actor = some tid) (present : (z.after.external.pipe? id).isSome = true)
    (finished : ∀ t, z.before.external.task? tid = some t → t.exitWork = none →
      (∀ ctx, t.phase ≠ .parked ctx) → False) :
    Llama2c.pipeBytes z.after id = Llama2c.pipeBytes z.before id := by
  obtain ⟨s,d,u,es⟩ := z
  have same (eq : u.external.pipes = s.external.pipes) : Llama2c.pipeBytes u id = Llama2c.pipeBytes s id := by
    simp only [Llama2c.pipeBytes,KernelData.pipe?,eq]
  cases d with
  | run input => exact same (KfFields.SinkRun.run_pipes inv.machineInv step)
  | schedule t => exact same (KfFields.SinkRun.schedule_pipes inv.machineInv step)
  | resume t a =>
    cases Option.some.inj actor
    obtain ⟨_,_,task,en,wait,_,_,found,phase,_⟩ := (KernelFrame.resume inv.machineInv step).trace
    exact (finished task found (by simp [Task.exitWork,phase]) (by simp [phase])).elim
  | reply a =>
    cases KernelFrame.reply inv.machineInv step with
    | syscall ref _ pending =>
      cases Option.some.inj (ref.selected.symm.trans actor)
      obtain ⟨_,found,phase⟩ := pendingSyscall_lookup ref
      exact (finished _ found (by simp [Task.exitWork,phase]) (by simp [phase])).elim
    | exit _ _ _ _ ran _ _ _ _ stored _ _ _ => exact exitQueue ran stored present
    | start current found phase =>
      cases Option.some.inj (current.symm.trans actor)
      exact (finished _ found (by simp [Task.exitWork,phase]) (by simp [phase])).elim
  | _ => cases actor

/-- Once the cut has frozen after exec, an accepted child turn can schedule the
killed task or process its exit work. Both preserve the still-held queue. -/
theorem afterEngineKill {pre w z v i q tid sink fd r joint run}
    (inv : Invariant installed pre z.before w) (after : Invariant installed (pre ++ [z]) z.after v)
    (step : Engine.step P z.before z.decision = .next z.after z.events)
    (active : Active pre i q) (child : q.child = some tid)
    (pr : childProjection (history pre) q = some run) (start : run.jointStart = some joint)
    (frozen : deadlinePrefix tid (attemptEdges (history pre) q) ≠ none)
    (reader : PipeSlot z.before fd r sink 0) (present : (z.after.external.pipe? sink).isSome = true)
    (no : sinkRead? r sink z = none) :
    Llama2c.pipeBytes z.after sink = Llama2c.pipeBytes z.before sink := by
  cases who : z.actor with
  | none => exact FrameProofs.actorless_sink _ _ who step
  | some a =>
    by_cases parent : a = pid1
    · exact parentNoSinkRead inv after step active child reader present (parent ▸ who) no
    obtain ⟨t,found⟩ := Frame.actor_present who step
    have mem := Std.TreeMap.mem_iff_isSome_getElem?.mpr (Option.isSome_of_eq_some found)
    have owned := (inv.endpoint.refined.lifetime.domain.task a mem).resolve_left parent
    rw [Proof.Launch.outstandingChild_eq_active installed pre inv.endpoint.monitor] at owned
    simp only [Proof.Launch.activeChild,active.1,Option.bind_some,active.2,child] at owned
    split at owned <;> try contradiction
    have aTid := Option.some.inj owned
    cases aTid
    have rid := Option.some.inj ((projectionTid pr).symm.trans child)
    have cold := noAwakeAt inv active child (.inl frozen)
    obtain ⟨x,member,ex⟩ := Extra.EngineReplay.exec_mem_of_projection pr start
    apply finishedTurn inv step who present
    intro t row live awake
    exact cold _ t parent row live awake
      (Extra.EngineReplay.windowImage ChildExec.imageStepFrame inv inv.sourceFacts active.2 active.1 child member (rid ▸ ex) row live)

end ProvableZdr.Gate.Proof.Sub.PostForkAttempts
