import ProvableZdr.Gate.Proof.Sub.KfSigkill.ReplyCurrentExit
import ProvableZdr.Gate.Proof.Sub.KfSigkill.SigKill
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Dispatch
import ProvableZdr.Gate.Contracts.Cleanup.OpenEvents
import ProvableZdr.Gate.Contracts.Cleanup.ReturnValue
import ProvableZdr.Gate.Contracts.Attempt.Wait

/-! # PID 1's SIGKILL of the live child (`LiveKill`)

The monitor's kill cut names the child and signal 9. For a live child with no committed exit, no
SIGKILL queued (`MaskSteps.Rows.queue`) and SIGKILL unblocked (`MaskSteps.Rows.mask`), the child is
its group's recipient, so `Kill.execute` either commits the group to a SIGKILL exit and returns 0, or
is refused with a nonzero error and leaves the kernel alone (`kill_live_effect`, a copy of
`Contracts.Sink.kill_child_effect`'s proof). PID 1 is quiet, so completion resumes it with that value:

* committed: the call is a `killCall` returning 0 and the commit stays (`child_transition_of_live_kill`);
* refused: the call is no `killCall` and only PID 1's row changes (`transition_of_killStep_gen`). -/

namespace ProvableZdr.Gate.Proof.KfSigkill
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls LinuxUserProofs Contracts.Sink

set_option quotPrecheck false
local notation "KillCallL" => privconst% ProvableZdr.Spec.Gate.Projection ProvableZdr.Spec.Gate.killCall
local notation "DeliveredL" => privconst% ProvableZdr.Spec.Gate.Projection ProvableZdr.Spec.Gate.deliveredKill
local notation "AliveL" => privconst% ProvableZdr.Spec.Gate.Projection ProvableZdr.Spec.Gate.stillAlive
local notation "DyingL" => privconst% ProvableZdr.Spec.Gate.Projection ProvableZdr.Spec.Gate.dyingOfKill

/-- The kernel after SIGKILL commits `group`: the wake, the new shared queue, the group exit. -/
def killCommitted (k : KernelData) (group : ProcessId) (tid : Tid) (q : List Signal.Info) : KernelData :=
  ((k.wakeForSignal group tid Signal.SIGKILL).1.modifyProcess group fun p => {p with sharedPending := q}).modifyProcess
    group fun p => {p with groupExit := some (.killed Signal.SIGKILL false)}

/-- `Contracts.Sink.kill_child_effect` (a copy of its proof) for an uncommitted target group with no
SIGKILL queued and a recipient: the call commits and returns 0, or is refused with a nonzero value
and no change. -/
theorem kill_live_effect (raw : RawArguments) {ctx after : Context} {out : Outcome}
    {parent : Task} {group : ProcessId}
    (selected : ctx.kernel.current = some pid1) (present : ctx.kernel.task? pid1 = some parent)
    (owner : parent.process = .namespaceInit)
    (groupAt : ctx.kernel.signalGroup? ⟨(raw.arg1.setWidth 32).toNat⟩ = some group)
    {family : Process} (groupFound : ctx.kernel.process? group = some family)
    (separate : group ≠ .namespaceInit)
    (sig : (raw.arg2.setWidth 32).toNat = Signal.SIGKILL)
    (positive : 0 < (raw.arg1.setWidth 32).toInt) (bounded : (raw.arg1.setWidth 32).toInt < pidMaxLimit)
    (fresh : family.groupExit = none) (freshStatus : family.exitStatus = none)
    (noPending : family.sharedPending.any (·.number == Signal.SIGKILL) = false)
    (recipient : (ctx.kernel.wakeForSignal group ⟨(raw.arg1.setWidth 32).toNat⟩ Signal.SIGKILL).2.isSome = true)
    (ran : (Kill.execute raw).run ctx = .ok (out,after)) :
    ((out = .returns 0 ∧ ∃ q, after.kernel = killCommitted ctx.kernel group ⟨(raw.arg1.setWidth 32).toNat⟩ q) ∨
      (∃ n, out = .returns n ∧ n ≠ 0 ∧ after.kernel = ctx.kernel)) ∧ after.events = ctx.events := by
  have caller : ctx.kernel.currentTask? = some parent := by simp [KernelData.currentTask?, selected, present]
  have notSame : group ≠ parent.process := by simpa [owner] using separate
  let tid : Tid := ⟨(raw.arg1.setWidth 32).toNat⟩
  have discard : SendSignal.discardInitStop group Signal.SIGKILL = pure false := rfl
  have action : SendSignal.action family Signal.SIGKILL = pure {} := rfl
  have queued (user : UserId) : SendSignal.queueEntry parent parent.process family user Signal.SIGKILL Signal.SI_USER =
      pure (.ok (Signal.Info.unqueued Signal.SIGKILL)) := rfl
  have allowed (blocked : Bool) : SendSignal.ignored ctx.kernel group blocked {} Signal.SIGKILL = pure false := by
    cases blocked <;> simp [SendSignal.ignored, KernelData.unkillable, separate] <;> rfl
  have normal : raw.arg1.setWidth 32 ≠ BitVec.intMin 32 := by
    intro eq
    rw [eq] at positive
    exact (by decide : ¬ 0 < (BitVec.intMin 32).toInt) positive
  simp only [Kill.execute, beq_eq_false_iff_ne.mpr normal, Int.not_le.mpr bounded, decide_false,
    Bool.or_self, Bool.false_eq_true, ite_false, Int.not_le.mpr positive, sig] at ran
  have kernelRead : getCurrentTask ctx = .ok (parent,ctx) := by
    simp only [getCurrentTask, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get,
      pure, StateT.pure, Except.bind, Except.pure, caller]
  simp only [sig, StateT.run, get, getThe, MonadStateOf.get, StateT.get, bind, StateT.bind,
    pure, StateT.pure, Except.pure, Except.bind, kernelRead, groupAt, groupFound,
    show ¬ Signal.NSIG < Signal.SIGKILL by decide, ite_false] at ran
  cases receiver : ((ctx.kernel.task? tid).map fun t => (⟨t.credentials,t.blockedSignals⟩ : ExitedLeader)) <|>
      family.exitedLeader with
  | none =>
    rw [receiver] at ran
    contradiction
  | some chosen =>
    rw [receiver] at ran
    simp only [fresh, freshStatus, noPending, Option.isSome_none, Bool.or_false, Bool.or_self, discard, action,
      allowed, queued, show Signal.SIGKILL ≠ Signal.SIGCONT by decide,
      show Signal.SIGKILL ≠ 0 by decide, beq_eq_false_iff_ne.mpr notSame, bind, StateT.bind,
      pure, StateT.pure, Except.pure, Except.bind, Bool.false_eq_true, ite_false] at ran
    cases woke : ctx.kernel.wakeForSignal group tid Signal.SIGKILL with
    | mk woken who =>
      have commitEq : ∀ q, killCommitted ctx.kernel group tid q =
          ((woken.modifyProcess group fun p => {p with sharedPending := q}).modifyProcess group
            fun p => {p with groupExit := some (.killed Signal.SIGKILL false)}) := by
        intro q; simp only [killCommitted, woke]
      dsimp only [tid] at woke commitEq
      rw [woke] at recipient
      simp only [woke, beq_eq_false_iff_ne.mpr notSame, Bool.false_eq_true, ite_false,
        modifyKernel, setKernel, get, getThe, MonadStateOf.get, StateT.get,
        modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, bind, StateT.bind,
        pure, StateT.pure, Except.pure, Except.bind] at ran
      cases who with
      | none => cases recipient
      | some chosen' =>
        simp only [Option.isSome_some] at ran
        repeat' split at ran
        all_goals
          try simp only [allowed, queued, woke, noPending, beq_eq_false_iff_ne.mpr notSame,
            Bool.false_eq_true, ite_false, bind, StateT.bind, StateT.get, StateT.modifyGet,
            pure, StateT.pure, Except.pure, Except.bind] at ran
          repeat' split at ran
        all_goals first | contradiction |
          (cases ran; first
            | exact ⟨.inl ⟨rfl, _, (commitEq _).symm⟩, rfl⟩
            | exact ⟨.inr ⟨_, rfl, by decide, rfl⟩, rfl⟩)

/-- The child is its group's SIGKILL recipient when it is live and does not block SIGKILL. -/
private theorem wake_child {k : KernelData} {tid : Tid} {t : Task} {group : ProcessId}
    {family : Process} (found : k.task? tid = some t) (member : t.process = group)
    (live : t.exitWork = none)
    (unblocked : Signal.member t.blockedSignals Signal.SIGKILL = false)
    (present : k.process? group = some family) :
    (k.wakeForSignal group tid Signal.SIGKILL).2 = some tid := by
  unfold KernelData.wakeForSignal
  simp [present, found, member, KernelData.wantsSignal, live, unblocked, Id.run]
  rfl

/-- PID 1's resumed reply: only its row changes. -/
private theorem resumed_kill {tid : Tid} {s : KernelState} {k : KernelData}
    (caller : KernelData.PendingSyscall k pid1) (ctx : Machine.ThreadContext) :
    ResumeKillStep tid k (Engine.resumeSyscall {s with external := k} caller ctx).external := by
  obtain ⟨found, phase, _⟩ := Contracts.Attempt.ref_task caller
  exact ResumeKillStep.set found _ rfl (by simp [Task.exitWork, phase])

/-- `LiveKill` from the reached facts: the monitor's kill cut, the masks, the process domain with
its one child, and the task leaders. -/
theorem liveKill_of {h s w u es answers} {tid : Tid} (inv : Invariant installed h s w) (mi : MachineInv s)
    (domain : ProcessDomain s.external (some tid)) (leaders : Procs.TaskLeaders s.external)
    (step : Engine.step P s (.reply answers) = .next u es) : LiveKill tid s u answers es := by
  intro call current pending nr arg1 alive
  have rows := MaskSteps.Rows.of_fields mi.masks
  obtain ⟨present, phase, selected⟩ := Contracts.Attempt.ref_task call
  obtain ⟨target, sig⟩ := inv.endpoint.refined.kill.pending call.task call.entry present (.inl phase) nr
  obtain ⟨_, _, child, _, _, _, _, lo, hi, arg, groupAt, family, found, _⟩ := target
  obtain rfl : tid = child := by
    have isIn : (s.external.process? child.toProcessId).isSome = true := by rw [found]; rfl
    have mem : child.toProcessId ∈ s.external.processes := by
      change (s.external.processes.get? child.toProcessId).isSome = true at isIn
      simpa using isIn
    rcases domain.group _ mem with init | same
    · have val := congrArg ProcessId.val init
      change child.val = 1 at val
      omega
    · have eq : child.toProcessId = tid.toProcessId := by simpa using same
      cases child; cases tid; exact (congrArg Tid.mk (congrArg ProcessId.val eq)).symm
  let args := Engine.syscallArguments call.entry.context
  have decoded : (⟨(args.arg1.setWidth 32).toNat⟩ : Tid) = tid := by
    simpa only [args, arg] using Contracts.Attempt.setWidth_tid hi
  have idNat : (args.arg1.setWidth 32).toNat = tid.val := congrArg Tid.val decoded
  have positive := BitVec.toInt_eq_toNat_of_lt (x := args.arg1.setWidth 32) (by
    rw [idNat]
    change tid.val < 2^22 at hi
    omega)
  obtain ⟨parent, hit, owner, _⟩ := inv.endpoint.pid1Process.task
  obtain rfl := Option.some.inj (hit.symm.trans present)
  have other : tid ≠ pid1 := by
    intro eq; have same := congrArg Tid.val eq; change tid.val = 1 at same; omega
  have separate : tid.toProcessId ≠ .namespaceInit := by
    intro eq; have same := congrArg ProcessId.val eq; change tid.val = 1 at same; omega
  -- the child's rows at `s`
  have aliveU := alive
  unfold aliveK at aliveU
  cases ht : s.external.task? tid with
  | none => rw [ht] at aliveU; simp at aliveU
  | some t =>
  rw [ht, found] at aliveU
  simp only [Option.any_some, Bool.and_eq_true, Option.isNone_iff_eq_none] at aliveU
  obtain ⟨liveT, ⟨freshG, freshS⟩, _⟩ := aliveU
  have noPending : family.sharedPending.any (·.number == Signal.SIGKILL) = false := by
    cases hany : family.sharedPending.any (·.number == Signal.SIGKILL) with
    | false => rfl
    | true =>
      obtain ⟨i, mem, num⟩ := List.any_eq_true.mp hany
      have dying := rows.queue tid t family ht found liveT freshG i (.inr mem) (by simpa using num)
      rw [freshS] at dying
      simp at dying
  have recip := wake_child ht (leaders tid t ht) liveT (rows.mask tid t ht) found
  -- the reply step
  have allow := inv.endpoint.pid1Process.seccomp call
  simp only [Engine.step, call.selected, Option.isNone_some, Bool.false_and, Bool.false_eq_true, ite_false,
    pending, Engine.replySyscall, allow] at step
  have number : Engine.syscallNumber call.entry.context = 62 := by
    apply BitVec.eq_of_toNat_eq; rw [nr]; rfl
  cases executed : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) with
  | error err => rw [executed] at step; cases err <;> contradiction
  | ok r =>
  rw [executed] at step
  rw [number] at executed
  obtain ⟨last, handler, events, tasks, _⟩ :=
    Cleanup.OpenEvents.dispatch_outcome_release (body := Kill.execute) rfl executed
  have procs : r.kernel.processes = last.kernel.processes :=
    (Walk.dispatch_rel (R := fun v => v.processes = last.kernel.processes) (post := fun _ => True)
      (handler := Kill.execute) rfl
      (fun {l o} body => by
        have same := handler.symm.trans body
        injection same with same
        injection same with h1 h2
        subst h2
        exact ⟨rfl, trivial⟩)
      (fun old quiet => quiet.processes.trans old) executed).1
  obtain ⟨outcome, eventsSame⟩ := kill_live_effect args
    (ctx := ⟨s.external, answers, [], none, Engine.cpuInfo P⟩) selected present owner
    (group := tid.toProcessId) (by rw [decoded]; exact groupAt) found separate
    (by change (args.arg2.setWidth 32).toNat = _; rw [sig]; rfl)
    (by rw [positive, idNat]; omega) (by rw [positive, idNat]; exact_mod_cast hi)
    freshG freshS noPending (by rw [decoded, recip]; rfl) handler
  have noEvents : r.events = [] := events.trans eventsSame
  have taskR : ∀ q, r.kernel.task? q = last.kernel.task? q := by
    intro q; simp only [KernelData.task?, tasks]
  have procR : ∀ q, r.kernel.process? q = last.kernel.process? q := by
    intro q; simp only [KernelData.process?, procs]
  have pid1At : r.kernel.task? pid1 = some call.task := by
    rw [taskR]
    rcases outcome with ⟨_, q, lastEq⟩ | ⟨_, _, _, lastEq⟩
    · rw [lastEq, decoded]
      exact (child_wake present other (show tid.toProcessId ≠ call.task.process by rw [owner]; exact separate)
        Signal.SIGKILL).2.2
    · rw [lastEq]; exact present
  have quietR : ∀ x, r.kernel.task? pid1 = some x → x.signalPending = false ∧ x.rseqNotify = false := by
    intro x got
    rw [pid1At] at got
    cases got
    obtain ⟨_, facts⟩ := mi.procs
    exact ⟨mi.pid1.pid1Quiet.not_pending present, mi.childCalls.refresh facts.tasks present⟩
  -- the observed call
  have hc : ∃ c, (Edge.mk s (.reply answers) u es).call = some c := by
    cases hcall : (Edge.mk s (.reply answers) u es).call with
    | some c => exact ⟨c, rfl⟩
    | none => simp [Edge.call, current, pending] at hcall
  obtain ⟨c, hcall⟩ := hc
  obtain ⟨call', pend', ctid, cnr, cargs⟩ := reply_call_pending current hcall
  obtain rfl : call' = call := Option.some.inj (pend'.symm.trans pending)
  obtain ⟨_, _, _, _, cres⟩ := Contracts.Attempt.call_reply (e := Edge.mk s (.reply answers) u es) rfl hcall
  rcases outcome with ⟨out0, q, lastEq⟩ | ⟨n, outN, nz, lastEq⟩
  · -- committed
    obtain ⟨caller, uEq⟩ := Contracts.Attempt.complete_returns out0 quietR step
    have value : Contracts.Attempt.callValue u pid1 = some 0 := by
      rw [uEq]; exact Contracts.Attempt.callValue_resumed caller 0
    rw [ctid] at cres
    rw [value] at cres
    have commit : (u.external.process? tid.toProcessId).bind Process.groupExit =
        some (.killed Signal.SIGKILL false) := by
      have uP : u.external.process? tid.toProcessId = r.kernel.process? tid.toProcessId := by rw [uEq]; rfl
      rw [uP, procR, lastEq]
      unfold killCommitted
      have wp := congrArg Option.isSome ((wake_parts s.external tid.toProcessId
        ⟨(args.arg1.setWidth 32).toNat⟩ Signal.SIGKILL).2.2 tid.toProcessId)
      simp only [Option.isSome_map, found, Option.isSome_some] at wp
      obtain ⟨g, hg⟩ := Option.isSome_iff_exists.mp wp
      rw [SigStep.process?_modifyProcess', if_pos rfl, SigStep.process?_modifyProcess', if_pos rfl, hg]
      rfl
    have dyingU : dyingK tid u.external = true := by
      unfold dyingK
      obtain ⟨p, hp, hg⟩ := Option.bind_eq_some_iff.mp commit
      simp [hp, hg, killedSig]
    have sent : KillCallL tid ⟨s, .reply answers, u, es⟩ = true := by
      change (Edge.mk s (.reply answers) u es).call.any (fun c => c.tid == pid1 && c.nr == 62 &&
        c.result == some 0 && c.args.arg1 == BitVec.ofNat 64 tid.val &&
        c.args.arg2 == BitVec.ofNat 64 Signal.SIGKILL) = true
      rw [hcall]
      simp only [Option.any_some, Bool.and_eq_true, beq_iff_eq]
      refine ⟨⟨⟨⟨ctid, by rw [cnr, nr]⟩, by rw [cres]; rfl⟩, by rw [cargs]; exact arg1⟩, by rw [cargs]; exact sig⟩
    have delivered : DeliveredL tid ⟨s, .reply answers, u, es⟩ = true := by
      change (AliveL tid s && (DyingL tid u || _)) = true
      rw [alive_def, dying_def, alive, dyingU]
      rfl
    exact child_transition_of_live_kill (by rw [alive_def]; exact alive) sent delivered commit
  · -- refused
    obtain ⟨caller, uEq⟩ := Contracts.Attempt.complete_returns outN quietR step
    have esEq := (Cleanup.completed_reply_value outN (fun x hx => (quietR x hx).1) step).2.2.1
    have value : Contracts.Attempt.callValue u pid1 = some n := by
      rw [uEq]; exact Contracts.Attempt.callValue_resumed caller n
    rw [ctid, value] at cres
    have nz' : n.toInt ≠ 0 := fun h => nz (BitVec.toInt_inj.mp (h.trans BitVec.toInt_zero.symm))
    have uP : u.external.process? tid.toProcessId = r.kernel.process? tid.toProcessId := by rw [uEq]; rfl
    have tablesR : ResumeKillStep tid s.external r.kernel :=
      ResumeKillStep.tables (tasks.trans (by rw [lastEq])) (procs.trans (by rw [lastEq]))
    refine transition_of_killStep_gen (p := family) (by rw [uP, procR, lastEq]; exact found)
      (by rw [uEq]; exact tablesR.trans (resumed_kill caller _)) (fun sent => ?_) ?_
    · exfalso
      change (Edge.mk s (.reply answers) u es).call.any (fun c => c.tid == pid1 && c.nr == 62 &&
        c.result == some 0 && c.args.arg1 == BitVec.ofNat 64 tid.val &&
        c.args.arg2 == BitVec.ofNat 64 Signal.SIGKILL) = true at sent
      rw [hcall] at sent
      simp only [Option.any_some, Bool.and_eq_true, beq_iff_eq] at sent
      obtain ⟨⟨⟨⟨_, _⟩, res⟩, _⟩, _⟩ := sent
      rw [cres] at res
      exact nz' (by simpa using res)
    · intro _ st mem
      rw [esEq, noEvents] at mem
      cases mem

end ProvableZdr.Gate.Proof.KfSigkill
