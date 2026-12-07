import ProvableZdr.Gate.Contracts.Cleanup.ReplyDomain
import ProvableZdr.Gate.Proof.ResumedWaitDomain

namespace ProvableZdr.Gate.Proof.Cleanup
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls
open ProvableZdr.Gate.Contracts.Attempt

/-- A recorded return from cleanup's exact-PID wait leaves only PID 1 in
the physical task and process tables. Stack growth before the child scan,
the driver release, and the rseq refresh on completion are included. -/
theorem returned_wait_reply_domain {h s w u events answers c} {tid : Tid}
    (inv : Invariant installed h s w) (step : Engine.step P s (.reply answers) = .next u events)
    (seen : (Edge.mk s (.reply answers) u events).call = some c) (owner : c.tid = pid1)
    (nr : c.nr = 61) (returned : c.result.isSome = true)
    (positive : 0 < tid.val) (bound : tid.val < pidMaxLimit) (arg : c.args.arg1 = BitVec.ofNat 64 tid.val)
    (flags : c.args.arg3 = 0) (usage : c.args.arg4 = 0) (tracked : outstandingChild h = some tid)
    (parent : ∀ p, s.external.process? tid.toProcessId = some p → p.parentThread = some pid1)
    (leader : ∀ t, s.external.task? tid = some t → t.process = tid.toProcessId)
    (tasks : s.external.tasksValid = true) (groups : s.external.processesValid = true) :
    ProcessDomain u.external none := by
  obtain ⟨r,dispatch,complete⟩ := Files.pid1_dispatch inv.endpoint.pid1Process step seen owner
  rw [nr] at dispatch
  obtain ⟨inner,last,tables,ran,kernel⟩ := execute_wait_run bound positive arg flags usage inv.endpoint.noKvm dispatch
  obtain ⟨ref,_,_,_,value⟩ := call_reply (e := ⟨s,.reply answers,u,events⟩) rfl seen
  obtain ⟨found,phase,selected⟩ := ref_task ref
  have chosen : inner.kernel.current = some pid1 := tables.current.trans (selected.trans (congrArg some owner))
  have atTask : inner.kernel.task? pid1 = some ref.task := by
    rw [←owner,task?_eq_of_tables tables]; exact found
  have active : inner.kernel.currentTask? = some ref.task := by simp [KernelData.currentTask?,chosen,atTask]
  have initial : ProcessDomain s.external (some tid) := tracked ▸ inv.endpoint.refined.lifetime.domain
  rcases (wait_run_frame ran).2.2.2 with ⟨⟨v,out⟩,kept⟩ | ⟨out,x,t,en,wait,cur,lookup,_,blocked⟩
  · have ran' := ran
    rw [out] at ran'
    have domain := returned_wait_domain_of_tables tables.tasks tables.processes active initial
      (fun p get => by
        have owned := parent p ((process?_eq_of_tables tables _).symm.trans get)
        simp [KernelData.parentProcess?,owned,atTask]) leader tasks groups ran'
    have same : r.kernel.task? pid1 = some ref.task := by
      rw [kernel]
      exact kept pid1 ref.task atTask (by rw [phase]; intro e w h; cases h)
    apply quiet_reply_domain (by rw [kernel]; exact domain) out _ complete
    intro t get
    cases Option.some.inj (same.symm.trans get)
    exact inv.endpoint.pid1Quiet.not_pending (by simpa only [owner] using found)
  · have stuck : ∀ t', r.kernel.task? pid1 = some t' → ∃ e w, t'.phase = .blocked e w := by
      intro t' get
      have ident := Option.some.inj (cur.symm.trans chosen)
      subst x
      rw [kernel,blocked,LinuxUserProofs.task?_setTask,if_pos rfl] at get
      cases get
      exact ⟨_,_,rfl⟩
    have noValue := complete_blocked out stuck complete
    rw [owner,noValue] at value
    simp [value] at returned

/-- A value observed on a resumed cleanup wait also certifies the physical
singleton, including a negative result that leaves the logical child ID set. -/
theorem resumed_wait_observation_domain {h s w u events answers c task entry addr} {tid : Tid}
    (inv : Invariant installed h s w) (step : Engine.step P s (.resume pid1 answers) = .next u events)
    (seen : (Edge.mk s (.resume pid1 answers) u events).call = some c) (returned : c.result.isSome = true)
    (found : s.external.task? pid1 = some task) (phase : task.phase = .blocked entry (.child (.pid tid) addr 0))
    (tracked : outstandingChild h = some tid) (different : tid ≠ pid1)
    (parent : ∀ p, s.external.process? tid.toProcessId = some p → p.parentThread = some pid1)
    (leader : ∀ t, s.external.task? tid = some t → t.process = tid.toProcessId)
    (tasks : s.external.tasksValid = true) (groups : s.external.processesValid = true) :
    ProcessDomain u.external none := by
  obtain ⟨_,_,_,_,_,_,_,_,value⟩ := call_resume (e := ⟨s,.resume pid1 answers,u,events⟩) rfl seen
  apply resumed_wait_domain step found phase (inv.endpoint.pid1Quiet.not_pending found) inv.endpoint.noKvm
    different (tracked ▸ inv.endpoint.refined.lifetime.domain) parent leader tasks groups
  simpa only [value,Option.isSome_map] using returned

end ProvableZdr.Gate.Proof.Cleanup
