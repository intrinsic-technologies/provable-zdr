import ProvableZdr.Gate.Proof.Sub.KfSigkill.ReplyCurrentDeliver
import ProvableZdr.Gate.Proof.Machine.Fields.Pid1
import ProvableZdr.Gate.Proof.Machine.Fields.MasksReply
import ProvableZdr.Gate.Proof.Machine.ForkRows
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.SignalEvents
import ProvableZdr.Gate.Proof.Machine.ChildReply
import ProvableZdr.Gate.Proof.Machine.StartFields
import ProvableZdr.Gate.Proof.Sub.KfSigkill.SigExit
import ProvableZdr.Gate.Proof.Sub.KfSigkill.RangedReply
import ProvableZdr.Gate.Proof.Machine.PrefixFromInv

/-! # A reply with a current task: the assembly

The branches of `reply_cases` with a current task:

* an observed call: the handler's `ResumeKillStep` and events (`HandlerKill`, a family hypothesis here),
  then completion (`completeSyscall_kill`) with the main proof's `MaskSteps.Rows` (`handler_rows`, the
  catalog of `MaskSteps.reply`) and `Procs.TaskLeaders` (`Fields.Pid1.replyHandler`) at the handler's
  kernel. PID 1's `kill` of the live child is its own family (`LiveKill`);
* an exit stage: the stage's `ResumeKillStep` and events (`ExitKill`, a family hypothesis here); the stage
  ends in `.exits`, so completion keeps the kernel;
* the exec completion does not occur (`noExecPhase`);
* a child start: closed here. -/

namespace ProvableZdr.Gate.Proof.KfSigkill
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls LinuxUserProofs LinuxUserProofs.VM

set_option quotPrecheck false
local notation "KillCallR" => privconst% ProvableZdr.Spec.Gate.Projection ProvableZdr.Spec.Gate.killCall

/-! ## Main-proof facts at the handler's kernel -/

private theorem rowsCatalog : ∀ n ∈ childReplyNumbers,
    n ∈ [2,3,8,9,10,11,12,33,34,42,61,117,119,218,230,293,302,318] ∨
    n ∈ [0,1,19,20] ∨ n = 16 ∨ n = 41 ∨ n = 57 ∨ n = 59 ∨ n = 62 ∨ n = 158 ∨ n = 228 ∨ n = 231 := by
  decide

/-- Only PID 1 issues `fork` and `kill`. -/
theorem parent_only {s : KernelState} (mi : MachineInv s) {t : Tid}
    (call : KernelData.PendingSyscall s.external t) {n : Nat}
    (number : (Engine.syscallNumber call.entry.context).toNat = n) (barred : n = 57 ∨ n = 62) :
    t = pid1 := by
  refine Classical.byContradiction (fun child => ?_)
  have listed := mi.childCalls.pending_number child call
  rw [number] at listed
  rcases barred with rfl | rfl <;> exact absurd listed (by decide)

/-- The main proof's `MaskSteps.Rows` on the kernel of any permitted handler (the catalog of
`MaskSteps.reply`, with `fork` by `ForkRows`). -/
theorem handler_rows {h s w answers t r} (inv : Invariant installed h s w) (mi : MachineInv s)
    (call : KernelData.PendingSyscall s.external t)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) :
    MaskSteps.Rows r.kernel := by
  have old := MaskSteps.Rows.of_fields mi.masks
  have listed := nrIn_of_mi mi call
  rcases rowsCatalog _ listed with simple | io | ioctl | socket | fork | exec | kill | arch | clock | group
  · exact MaskSteps.simple_rows old mi.sockets simple ran
  · exact MaskSteps.IO.transfer_rows old (Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions)
      mi.sockets (ChildCases.callerTargets mi call) io ran
  · have n : Engine.syscallNumber call.entry.context = 16 := BitVec.eq_of_toNat_eq ioctl
    exact MaskSteps.ioctl_rows old (ChildCases.ioctlSite mi call n) (n ▸ ran)
  · have n : Engine.syscallNumber call.entry.context = 41 := BitVec.eq_of_toNat_eq socket
    exact MaskSteps.socket_rows old (n ▸ ran)
  · have n : Engine.syscallNumber call.entry.context = 57 := BitVec.eq_of_toNat_eq fork
    have frame := (ForkRows.pending mi call n ran).1
    exact MaskSteps.Rows.of_fields (s := {s with external := r.kernel}) (frame.masks mi.masks)
  · exact MaskSteps.Exec.execve_rows inv mi call (BitVec.eq_of_toNat_eq exec) ran
  · have parent := parent_only mi call kill (.inr rfl)
    subst parent
    have n : Engine.syscallNumber call.entry.context = 62 := BitVec.eq_of_toNat_eq kill
    exact MaskSteps.kill_rows inv mi call kill (n ▸ ran)
  · exact (MaskSteps.arch_rows mi call (BitVec.eq_of_toNat_eq arch) ran).1.1
  · have n : Engine.syscallNumber call.entry.context = 228 := BitVec.eq_of_toNat_eq clock
    exact MaskSteps.clock_rows old (n ▸ ran)
  · exact MaskSteps.exit_group_rows inv mi call (BitVec.eq_of_toNat_eq group) ran

/-! ## Single-task updates at a present task -/

theorem ResumeKillStep.modifyAt {tid q : Tid} {k : KernelData} {t : Task} (hit : k.task? q = some t)
    (f : Task → Task) (proc : (f t).process = t.process) (work : (f t).exitWork = t.exitWork) :
    ResumeKillStep tid k (k.modifyTask q f) := by
  refine ResumeKillStep.of_views (fun p found => ⟨p, found, rfl, rfl⟩) ?_
  rw [task?_modifyTask]
  split
  · rename_i eq
    subst eq
    simp [hit, proc, work]
  · rfl

theorem KillReady.modifyAt {tid o : Tid} {k : KernelData} {t : Task} (hit : k.task? o = some t)
    (f : Task → Task) (proc : (f t).process = t.process) (pend : (f t).pendingSignals = t.pendingSignals)
    (work : (f t).exitWork = t.exitWork) (ready : KillReady tid o k) : KillReady tid o (k.modifyTask o f) := by
  intro t' p ht member hp fresh i queued num
  have dying : dyingK tid (k.modifyTask o f) = dyingK tid k := by
    unfold dyingK
    have procs : (k.modifyTask o f).process? tid.toProcessId = k.process? tid.toProcessId := rfl
    rw [procs, task?_modifyTask]
    split
    · rename_i eq
      subst eq
      simp [hit, work]
    · rfl
  rw [dying]
  rw [task?_modifyTask, hit] at ht
  simp only [ite_true, Option.map_some, Option.some.injEq] at ht
  subst ht
  exact ready t p hit (proc ▸ member) hp fresh i (pend ▸ queued) num

theorem LeaderT.modifyAt {tid q : Tid} {k : KernelData} {t : Task} (hit : k.task? q = some t)
    (f : Task → Task) (proc : (f t).process = t.process) (lead : LeaderT tid k) :
    LeaderT tid (k.modifyTask q f) := by
  intro t' found
  rw [task?_modifyTask] at found
  split at found
  · rename_i eq
    subst eq
    rw [hit] at found
    simp only [Option.map_some, Option.some.injEq] at found
    subst found
    rw [proc]
    exact lead t hit
  · exact lead t' found

/-! ## The observed call of a reply -/

/-- The observed kill of an edge names its caller, number and target. -/
theorem killCall_info {e : Edge} {tid : Tid} (sent : KillCallR tid e = true) :
    ∃ c, e.call = some c ∧ c.tid = pid1 ∧ c.nr = 62 ∧ c.args.arg1 = BitVec.ofNat 64 tid.val := by
  change e.call.any (fun c => c.tid == pid1 && c.nr == 62 && c.result == some 0 &&
    c.args.arg1 == BitVec.ofNat 64 tid.val && c.args.arg2 == BitVec.ofNat 64 Signal.SIGKILL) = true at sent
  cases hc : e.call with
  | none => rw [hc] at sent; cases sent
  | some c =>
    rw [hc] at sent
    simp only [Option.any_some, Bool.and_eq_true, beq_iff_eq] at sent
    exact ⟨c, rfl, sent.1.1.1.1, sent.1.1.1.2, sent.1.2⟩

/-- The observed call of a reply is the current task's pending call. -/
theorem reply_call_pending {s u : KernelState} {answers es} {t : Tid} {c : Call}
    (current : s.external.current = some t) (seen : (Edge.mk s (.reply answers) u es).call = some c) :
    ∃ call : KernelData.PendingSyscall s.external t, s.external.pendingSyscall? t = some call ∧ c.tid = t ∧
      c.nr = (Engine.syscallNumber call.entry.context).toNat ∧ c.args = Engine.syscallArguments call.entry.context := by
  obtain ⟨ref, pend, nr, args, _⟩ := Contracts.Attempt.call_reply (e := Edge.mk s (.reply answers) u es) rfl seen
  obtain ⟨sel, _, _⟩ := pendingSyscall_lookup ref
  have same : c.tid = t := Option.some.inj (sel.symm.trans current)
  subst same
  exact ⟨ref, pend, rfl, nr, args⟩

/-- An edge whose current task has no pending call observes no call. -/
theorem no_call_of_phase {s u : KernelState} {answers es} {t : Tid} {task : Task}
    (current : s.external.current = some t) (found : s.external.task? t = some task)
    (notSyscall : ∀ entry, task.phase ≠ .syscall entry) :
    (Edge.mk s (.reply answers) u es).call = none := by
  cases hc : (Edge.mk s (.reply answers) u es).call with
  | none => rfl
  | some c =>
    obtain ⟨call, _, _, _, _⟩ := reply_call_pending current hc
    obtain ⟨_, present, phase⟩ := pendingSyscall_lookup call
    rw [found] at present
    cases present
    exact (notSyscall _ phase).elim

theorem noCall_of_none {e : Edge} {tid : Tid} (none_ : e.call = none) : KillCallR tid e = false := by
  change e.call.any _ = false
  rw [none_]
  rfl

/-! ## Events of a start -/

private theorem start_keeps (address : BitVec 64) :
    Contracts.Reply.HandlerEvents.KeepsEvents (Clone.start address) := by
  open Contracts.Reply.HandlerEvents in
  unfold Clone.start
  apply keepGrowing
  unfold getCurrent writeUser32
  repeat' first
    | apply keepWrite
    | handler_event_step

theorem start_events {k : KernelData} {address answers cpu r}
    (ran : Syscalls.run k answers (Clone.start address) cpu = .ok r) : r.events = [] := by
  have keep : Contracts.Reply.HandlerEvents.KeepsEvents (Outcome.returns <$> Clone.start address) := by
    intro ctx v last body
    rw [StateT.run_map] at body
    cases h : (Clone.start address).run ctx with
    | error e => rw [h] at body; cases body
    | ok p =>
      rw [h] at body
      cases body
      exact start_keeps address h
  unfold Syscalls.run runOutcome at ran
  cases eq : (Outcome.returns <$> Clone.start address).run { kernel := k, answers := answers, cpu := cpu } with
  | error stop => rw [eq] at ran; cases ran
  | ok pair =>
    obtain ⟨out, ctx⟩ := pair
    rw [eq] at ran
    have ev := keep eq
    simp only [bind, Except.bind, pure, Except.pure] at ran
    split at ran
    · cases ran
    · cases ran; exact ev

/-! ## The exit stage ends in `.exits` -/

theorem exiting_outcome {k : KernelData} {answers cpu r} {work : Task.ExitWork}
    (ran : Syscalls.runOutcome k answers (Syscalls.advanceExit work) cpu = .ok r) : r.outcome = .exits := by
  obtain ⟨last, body, _⟩ := Walk.runOutcome_ok ran
  unfold Syscalls.advanceExit at body
  exact Walk.retry_exit (P := fun _ => True) (Q := fun v _ => v = .exits)
    (fun _ _ _ _ _ _ _ => trivial) (fun {c l v} _ run => advance_exits work none run) trivial body

/-! ## The assembly -/

/-- The handler of a pending call, other than PID 1's `kill` of the live child, keeps the child's
kill fields and emits no SIGKILL exit of a live child. -/
def HandlerKill (tid : Tid) (s : KernelState) (answers : List Answer) : Prop :=
  ∀ t (call : KernelData.PendingSyscall s.external t) r,
    s.external.current = some t → s.external.pendingSyscall? t = some call →
    Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r →
    ¬ (t = pid1 ∧ (Engine.syscallNumber call.entry.context).toNat = 62 ∧
      (Engine.syscallArguments call.entry.context).arg1 = BitVec.ofNat 64 tid.val ∧
      aliveK tid s.external = true) →
    ResumeKillStep tid s.external r.kernel ∧ NoKillExit tid s.external r.events

/-- PID 1's `kill` of the live child gives the child's transition. -/
def LiveKill (tid : Tid) (s u : KernelState) (answers : List Answer) (es : List Event) : Prop :=
  ∀ (call : KernelData.PendingSyscall s.external pid1),
    s.external.current = some pid1 → s.external.pendingSyscall? pid1 = some call →
    (Engine.syscallNumber call.entry.context).toNat = 62 →
    (Engine.syscallArguments call.entry.context).arg1 = BitVec.ofNat 64 tid.val →
    aliveK tid s.external = true →
    ChildKillTransition tid ⟨s, .reply answers, u, es⟩

/-- An exit stage keeps the child's kill fields and emits no SIGKILL exit of a live child. -/
def ExitKill (tid : Tid) (s : KernelState) (answers : List Answer) : Prop :=
  ∀ t task work r, s.external.current = some t → s.external.task? t = some task →
    task.phase = .exiting work →
    Syscalls.runOutcome s.external answers (Syscalls.advanceExit work) (Engine.cpuInfo P) = .ok r →
    ResumeKillStep tid s.external r.kernel ∧ NoKillExit tid s.external r.events

/-- A reply with a current task, from the handler, live-kill and exit-stage families. -/
theorem reply_current_of {h s w u es answers} {tid owner : Tid} {p : Process}
    (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.reply answers) = .next u es)
    (retained : u.external.process? tid.toProcessId = some p)
    (current : s.external.current = some owner)
    (handler : HandlerKill tid s answers) (live : LiveKill tid s u answers es)
    (exiting : ExitKill tid s answers) :
    ChildKillTransition tid ⟨s, .reply answers, u, es⟩ := by
  obtain ⟨_, facts⟩ := mi.procs
  rcases reply_cases mi.seccomp step with ⟨none_, _⟩ | ⟨t, cur, cases⟩
  · rw [current] at none_; cases none_
  · rcases cases with ⟨call, r, pending, ran, done_⟩ | ⟨task, work, r, found, phase, ran, done_⟩ |
      ⟨task, _, found, phase, _, _⟩ | ⟨task, ctx, addr, result, found, phase, ran, done_⟩
    · by_cases isLive : t = pid1 ∧ (Engine.syscallNumber call.entry.context).toNat = 62 ∧
          (Engine.syscallArguments call.entry.context).arg1 = BitVec.ofNat 64 tid.val ∧
          aliveK tid s.external = true
      · obtain ⟨rfl, n, a, al⟩ := isLive
        exact live call cur pending n a al
      · obtain ⟨hk, ev⟩ := handler t call r cur pending ran isLive
        obtain ⟨⟨_, ready, noRestore⟩, _⟩ := ChildCases.handlerKept inv mi pending ran
        have rows := handler_rows inv mi call ran
        have leaders := (Fields.Pid1.replyHandler inv mi call pending ran).leaders
        have comp := completeSyscall_kill (tid := tid) ready rows leaders noRestore done_
        have events := Extra.EngineReplay.completionEvents ready noRestore done_
        refine transition_of_killStep_gen retained (hk.trans comp) ?_ (ev.of_eq events)
        intro sent
        obtain ⟨c, seen, caller, nr, arg⟩ := killCall_info sent
        obtain ⟨call', pend', ct, cn, ca⟩ := reply_call_pending cur seen
        rw [pending] at pend'
        obtain rfl := Option.some.inj pend'
        cases al : aliveK tid s.external with
        | false => rfl
        | true =>
          rw [ca] at arg
          exact absurd ⟨ct.symm.trans caller, cn.symm.trans nr, arg, al⟩ isLive
    · have out := exiting_outcome ran
      obtain ⟨ue, ee, _⟩ := completeSyscall_exits out done_
      obtain ⟨hk, ev⟩ := exiting t task work r cur found phase ran
      have none_ := no_call_of_phase (u := u) (es := es) (answers := answers) cur found
        (fun e h => by rw [phase] at h; cases h)
      refine transition_of_killStep_gen retained (by rw [ue]; exact hk) ?_ (ev.of_eq ee)
      intro sent
      rw [noCall_of_none none_] at sent
      cases sent
    · exact (ChildCases.noExecPhase mi found phase).elim
    · obtain ⟨tasks, groups⟩ := StartFields.tables ran
      have readyS := Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions
      have ready : Files.DeliveryReady result.kernel :=
        (Walk.run_action (Walk.cloneStart addr) ran).ready readyS
      have here : result.kernel.task? t = some task := by
        simpa only [KernelData.task?, tasks] using found
      let f := fun (x : Task) => {x with phase := .user}
      have work0 : task.exitWork = none := by simp [Task.exitWork, phase]
      have workF : (f task).exitWork = task.exitWork := by simp [f, Task.exitWork, phase]
      have stored : ResumeKillStep tid s.external result.kernel := ResumeKillStep.tables tasks groups
      have entered : ResumeKillStep tid result.kernel (result.kernel.modifyTask t f) :=
        ResumeKillStep.modifyAt here f rfl workF
      have rowsS := MaskSteps.Rows.of_fields mi.masks
      have rowsR : MaskSteps.Rows result.kernel :=
        ⟨fun id x hx => rowsS.mask id x (by simpa only [KernelData.task?, tasks] using hx),
          fun id x q hx hq => rowsS.queue id x q (by simpa only [KernelData.task?, tasks] using hx)
            (by simpa only [KernelData.process?, groups] using hq)⟩
      have leadersR : Procs.TaskLeaders result.kernel := Procs.TaskLeaders.of_tables facts.leaders tasks
      have kr : KillReady tid t result.kernel :=
        KillReady.of_leaders rowsR leadersR (fun x hx => by rw [here] at hx; cases hx; exact work0)
      have lead : LeaderT tid result.kernel := fun x hx => leadersR tid x hx
      have readyF := ready_modifyTask ready t f (fun _ => rfl)
      have deliver := deliverSignals_kill readyF (kr.modifyAt here f rfl rfl workF)
        (lead.modifyAt here f rfl) done_
      have events := Extra.EngineReplay.deliveryEvents readyF done_
      have none_ := no_call_of_phase (u := u) (es := es) (answers := answers) cur found
        (fun e h => by rw [phase] at h; cases h)
      refine transition_of_killStep_gen retained (stored.trans (entered.trans deliver)) ?_ ?_
      · intro sent
        rw [noCall_of_none none_] at sent
        cases sent
      · refine NoKillExit.of_noExits ?_
        rw [events, start_events ran]
        intro _ _ m
        cases m

end ProvableZdr.Gate.Proof.KfSigkill
