import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Retained
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Waiting
import ProvableZdr.Gate.Proof.Machine.Extra.ChildPauseRetry

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserProofs LinuxUserProofs.TwoProcessFrame

/-- Calls by the child can change validity. With no device events they leave
the active attempt and every attempt row unchanged. -/
private theorem childCallRows {h : List Edge} {e : Edge} {c : Call} (call : e.call = some c)
    (child : c.tid ≠ pid1) (quiet : e.events = [])
    (requests : e.after.external.drivers.nsmRequests = e.before.external.drivers.nsmRequests) :
    (monAt installed (h ++ [e])).attempts = (monAt installed h).attempts ∧
    (monAt installed (h ++ [e])).active = (monAt installed h).active := by
  have ns := nsm_silent requests
  generalize old : monAt installed h = m
  have keep : (observe installed m e).attempts = m.attempts ∧ (observe installed m e).active = m.active := by
    have out : e.events.filterMap installed.vsock.output = [] := by rw [quiet]; rfl
    unfold observe
    rw [out,ns,call]
    simp [child,Id.run,bind,pure,forIn]
    repeat' first | split | constructor | rfl
  simpa only [monAt,monitor,List.foldl_append,List.foldl_cons,List.foldl_nil] using (old ▸ keep)

/-- At an accepted retry of a non-init pause, the only changed task is the same
blocked caller, now interrupted. A compatible current engine prefix for that
caller would put the standalone task in a wait forbidden by T1p. -/
theorem childPauseStep {h s w u tid answers es t entry} (inv : Invariant installed h s w)
    (mi : MachineInv s) (held : EngineReplay h s) (safe : Llama2c.PrefixConfined engineElf)
    (child : tid ≠ pid1) (row : s.external.task? tid = some t) (phase : t.phase = .blocked entry .pause)
    (step : Engine.step P s (.resume tid answers) = .next u es) :
    EngineReplay (h ++ [⟨s,.resume tid answers,u,es⟩]) u := by
  obtain ⟨_,procs⟩ := mi.procs
  have off := Procs.blocked_off_current procs.tasks row phase
  obtain ⟨r,ran,after⟩ := ProvableZdr.Gate.Proof.Resume.resume_cases step
  obtain ⟨_,_,ext,quiet⟩ := ChildTrack.pause_retry_kernel mi.pid1.noKvm row phase off ran
  have silent : es = [] := by
    have actual := step
    simp only [Engine.step] at actual
    split at actual
    · contradiction
    · have actual := (privconst% ProvableZdr.Gate.Proof.Machine.ChildResume ProvableZdr.Gate.Proof.Resume.next_of_ite) actual
      have actual := (privconst% ProvableZdr.Gate.Proof.Machine.ChildResume ProvableZdr.Gate.Proof.Resume.next_of_ite) actual
      rw [ran] at actual
      simp only [Rseq.guardTransition] at actual
      split at actual
      · exact (Step.Result.next.inj actual).2.symm.trans quiet
      · contradiction
  let e := Edge.mk s (.resume tid answers) u es
  let pending := {t with phase := Task.Phase.interrupted entry .ERESTARTNOHAND}
  have kernel : u.external = afterSleepInterrupt s.external tid t entry := (congrArg X86.State.external after).trans ext
  have now : u.external.task? tid = some pending := by
    rw [kernel]; change (KernelData.setTask _ tid _).task? tid = _; simp [task?_setTask,pending]
  have peer {id} (dif : tid ≠ id) : u.external.task? id = s.external.task? id := by
    rw [kernel]; exact afterSleepInterrupt_other_task _ _ _ _ _ dif
  let c := Call.mk tid (Engine.syscallNumber entry.context).toNat (Engine.syscallArguments entry.context) none
  have call : e.call = some c := by simp [e,Edge.call,row,phase,now,pending,c]
  have requests : e.after.external.drivers.nsmRequests = e.before.external.drivers.nsmRequests := by simp only [e,kernel]; rfl
  obtain ⟨attempts,active⟩ := childCallRows (h := h) call child silent requests
  have owner := ((inv.endpoint.refined.lifetime.domain.task tid
    (Std.TreeMap.mem_iff_isSome_getElem?.mpr (Option.isSome_of_eq_some row))).resolve_left child).symm
  apply retainedStep (e := e) inv held attempts active
  · rw [outstandingChild_snoc]; simp [childAfter,call,c,child]
  · intro id win
    apply ignoredCut win
    · change e.call.any _ = false
      simp [call,c]
    · have groups : e.after.external.process? id.toProcessId = e.before.external.process? id.toProcessId := by
        simp only [e,kernel]; rfl
      by_cases same : tid = id
      · subst id
        rw [Contracts.Attempt.deliveredKill_def,Contracts.Attempt.stillAlive_def,skipped_dying,skipped_exits]
        simp only [e,groups,now,row,Task.exitWork,phase,pending,silent,List.filterMap_nil,List.any_nil,
          Option.any_some,Option.any_none,Bool.or_false]
        cases pr : s.external.process? tid.toProcessId with
        | none => rfl
        | some p => cases group : p.groupExit <;> cases exit : p.exitStatus <;> simp [group,exit]
      · exact noDeliveryOfRows silent (peer same) groups
  · exact fun _ => rfl
  · intro id target _ atTarget live image
    have spaces : u.external.spaces = s.external.spaces := by rw [kernel]; rfl
    have groups : e.after.external.process? id.toProcessId = e.before.external.process? id.toProcessId := by
      simp only [e,kernel]; rfl
    by_cases same : tid = id
    · subst id
      cases Option.some.inj (now.symm.trans atTarget)
      exact ⟨t,row,by simp [Task.exitWork,phase],by simpa only [e,childExecutable,now,row,Option.bind_some,pending,KernelData.space?,spaces] using image,
        unkilled_congr groups,fun ctx parked => by rw [phase] at parked; cases parked⟩
    · refine ⟨target,(peer same).symm.trans atTarget,live,?_,unkilled_congr groups,fun ctx parked => ⟨ctx,parked⟩⟩
      simpa only [e,childExecutable,peer same,KernelData.space?,spaces] using image
  · intro id _ picked
    exact beq_iff_eq.mp picked ▸ owner
  · intro idx q run joint b req weights loaded past solo _ cur launch walk src
    have who := Option.some.inj (owner.symm.trans cur.2.1)
    subst tid
    exact (noWaitingAtPrefix launch safe walk.history.admitted src row entry (.inl ⟨.pause,phase⟩)).elim

end ProvableZdr.Gate.Proof.Extra.EngineReplay
