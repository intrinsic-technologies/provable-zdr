import ProvableZdr.Gate.Contracts.Cleanup.PauseGuard
import ProvableZdr.Gate.Contracts.Wire.Schedule
import LinuxUserProofs.VM.Decisions
import ProvableZdr.Gate.Contracts.Wire.Accounting

namespace ProvableZdr.Gate.Proof.GateCase
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs

/-- Rejection conditions for decisions that cannot commit a syscall, signal,
timer expiration, external reap or context switch. -/
inductive RejectedNonrun (s : KernelState) : Decision → Prop where
  | schedule {tid} (absent : s.external.task? tid = none) : RejectedNonrun s (.schedule tid)
  | scheduleOtherPending {tid task entry} (cur : s.external.current = some pid1)
      (present : s.external.task? pid1 = some task) (pending : task.phase = .syscall entry)
      (other : tid ≠ pid1) : RejectedNonrun s (.schedule tid)
  | reply {answers task} (cur : s.external.current = some pid1)
      (present : s.external.task? pid1 = some task) (user : task.phase = .user) : RejectedNonrun s (.reply answers)
  | replyIdle {answers} (idle : s.external.current = none) (notice : s.external.notifyingChild = none) :
      RejectedNonrun s (.reply answers)
  | resume {tid answers} (free : ∀ task, s.external.task? tid = some task →
      ∀ ent wait, task.phase ≠ .blocked ent wait) : RejectedNonrun s (.resume tid answers)
  | resumePending {tid answers task entry} (cur : s.external.current = some pid1)
      (present : s.external.task? pid1 = some task) (pending : task.phase = .syscall entry) :
      RejectedNonrun s (.resume tid answers)
  | trigger {fd answers} (noTimer : ∀ f, s.external.openFiles.openFiles.get? fd = some f →
      ∀ state, f.target.testTimerfd ≠ .is state) : RejectedNonrun s (.trigger fd answers)
  | triggerUnarmed {fd answers} (timers : VM.NoArmedTimer s.external) : RejectedNonrun s (.trigger fd answers)
  | reap {pid} (noZombie : ∀ p, s.external.process? pid = some p →
      p.parentThread.isSome ∨ p.exitStatus = none) : RejectedNonrun s (.reapExternal pid)

private theorem trigger_no_timer {s : KernelState} {fd} (noTimer : ∀ f,
    s.external.openFiles.openFiles.get? fd = some f → ∀ state, f.target.testTimerfd ≠ .is state) (answers) :
    Engine.step P s (.trigger fd answers) = .reject := by
  have failed : Syscalls.run s.external answers (Syscalls.trigger fd) (Engine.cpuInfo P) = .error (.input .invalid) := by
    cases present : s.external.openFiles.openFiles.get? fd with
    | none =>
      rw [Std.TreeMap.get?_eq_getElem?] at present
      simp [Syscalls.run,Syscalls.runOutcome,Syscalls.trigger,present,StateT.run,bind,StateT.bind,
        get,getThe,MonadStateOf.get,StateT.get,pure,Except.bind,Except.pure,throw,throwThe,
        MonadExceptOf.throw,StateT.lift,Functor.map,StateT.map]
    | some f =>
      have lookup := present
      rw [Std.TreeMap.get?_eq_getElem?] at lookup
      cases kind : f.target.testTimerfd <;>
        first | exact (noTimer _ present _ kind).elim |
          simp [Syscalls.run,Syscalls.runOutcome,Syscalls.trigger,lookup,kind,StateT.run,bind,StateT.bind,
            get,getThe,MonadStateOf.get,StateT.get,pure,Except.bind,Except.pure,throw,throwThe,
            MonadExceptOf.throw,StateT.lift,Functor.map,StateT.map]
  simp [Engine.step,failed,Step.Result.ofStop]

/-- A process outside the live parent's bounded process table cannot be reaped.
PID 1 itself has no waitable status. The optional child requires its concrete
parent or its current non-zombie status. -/
theorem no_external_reap {h s w} (inv : Invariant installed h s w) (pid : ProcessId)
    (child : ∀ t, outstandingChild h = some t → pid = t.toProcessId →
      ∀ p, s.external.process? pid = some p → p.parentThread.isSome ∨ p.exitStatus = none) :
    RejectedNonrun s (.reapExternal pid) := by
  apply RejectedNonrun.reap
  intro p get
  have mem : pid ∈ s.external.processes := Std.TreeMap.mem_iff_isSome_getElem?.mpr
    (show (s.external.process? pid).isSome = true by rw [get]; rfl)
  rcases inv.endpoint.refined.lifetime.domain.group pid mem with init | other
  · subst pid
    obtain ⟨parent,found,_,leader,_⟩ := inv.endpoint.pid1Process.group
    rw [get] at found
    cases Option.some.inj found
    exact .inr (by simp [Process.exitStatus,leader])
  · cases present : outstandingChild h with
    | none => rw [present] at other; contradiction
    | some t =>
      rw [present] at other
      exact child t present (Option.some.inj other) p get

/-- All five decision families can reject without changing the state or trace.
Explicit local tests keep successful syscall completions on their semantic
site, including writes that reserve a new frame. -/
theorem rejected_nonrun {h s w d} (off : RejectedNonrun s d) : Quiet h s w d := by
  have reject : Engine.step P s d = .reject := by
    cases off with
    | schedule absent => exact VM.engine_schedule_absent absent
    | scheduleOtherPending cur found pending other => exact VM.engine_schedule_other_pending cur found pending other
    | reply cur found user => exact VM.engine_reply_user _ cur found user
    | replyIdle idle notice => simp [Engine.step,idle,notice]
    | resume free => exact VM.engine_resume_notBlocked _ _ free
    | resumePending cur found pending => exact VM.engine_resume_pending _ _ cur found pending
    | trigger other => exact trigger_no_timer other _
    | triggerUnarmed timers => exact VM.engine_trigger_unarmed _ _ timers
    | @reap pid live =>
      have none : s.external.reapExternal pid = Option.none := by
        unfold KernelData.reapExternal
        cases get : s.external.process? pid with
        | none => rfl
        | some p =>
          change (if (p.parentThread.isNone && p.exitStatus.isSome) = true then some () else none).bind _ = none
          rcases live p get with par | status
          · cases hp : p.parentThread <;> simp_all
          · simp [status]
      simp [Engine.step,none]
  simp [Quiet,reject]

/-- Non-run inputs discharged from their task and descriptor observations. -/
inductive NonrunCase (h : List Edge) (s : KernelState) : Decision → Prop where
  | reject {d} (off : RejectedNonrun s d) : NonrunCase h s d
  | pause {c : KernelData.PendingSyscall s.external pid1} (site : siteAt h s = .cleanup)
      (pending : s.external.pendingSyscall? pid1 = some c) (nr : Engine.syscallNumber c.entry.context = 34) :
      NonrunCase h s (.reply [])
  | current {task} (history : h ≠ []) (cur : s.external.current = some pid1)
      (found : s.external.task? pid1 = some task) (phase : task.phase = .user ∨ ∃ en, task.phase = .syscall en) :
      NonrunCase h s (.schedule pid1)

/-- Discharge the rejected alternatives and the successful scheduling of
the current task. An accepted syscall reply or resume requires its own
transition proof, including its plan update on the first packet. -/
theorem nonrun_decisions {h s w d} (inv : Invariant installed h s w) (branch : NonrunCase h s d) :
    Quiet h s w d := by
  cases branch with
  | reject off => exact rejected_nonrun off
  | pause site pending nr =>
    obtain ⟨u,_,step,_,_,_,_,_,_,_,log,_,_⟩ := Cleanup.pid1_pause_edge inv pending nr
    unfold Quiet
    rw [step]
    exact ⟨Cleanup.pid1_pause_effect inv site pending nr step,
      by simp [planned,framesAt,sessionFrames,vsockOut], congrArg Prod.fst (nsm_silent log)⟩
  | current hist cur found phase => exact schedule_current inv hist cur found phase

/-- Project the driver's one-request append into the measured edge observer. -/
theorem submitted_request {e : Edge} {request : List UInt8}
    (submitted : e.after.external.drivers.nsmRequests = e.before.external.drivers.nsmRequests.push request) :
    (installed.nsm.observe e).1 = [octets request] := by
  change ((e.after.external.drivers.nsmRequests.extract _ _).toList.map octets) = _
  simp [submitted, Array.extract_push, Nat.not_succ_le_self]

end ProvableZdr.Gate.Proof.GateCase
