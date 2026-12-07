import ProvableZdr.Gate.Proof.Sub.KfSigkill.KillStage
import ProvableZdr.Gate.Proof.Sub.KfSigkill.KillTables
import ProvableZdr.Gate.Contracts.Sink.Kill

/-! # `KillAt` through PID 1's `kill` of the child (62), and the kill clause

`kill_effect_kill` is `Contracts.Sink.kill_child_effect` (a copy of its proof, as
`PubKill.kill_child_effect_pub`), with what the kill clause needs. PID 1 holds CAP_KILL
(`Credentials.initCred`), so the permission test passes. The handler leaves the group unchanged
only when the group has exited, has a committed exit, or already holds a SIGKILL. Otherwise the
new shared queue holds a SIGKILL.

The target is the child `tid` (`ProcessDomain`). Its live leader takes the wake (`wake_leader`),
so a queued or committed SIGKILL marks it. A live child with no committed exit holds no SIGKILL
(`ActiveSigkillQueuedDying`), so PID 1's kill of a live child marks it. -/

namespace ProvableZdr.Gate.Proof.KfSigkill
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls LinuxUserProofs Contracts.Sink

set_option quotPrecheck false
local notation "Alive" => privconst% ProvableZdr.Spec.Gate.Projection ProvableZdr.Spec.Gate.stillAlive

/-- The effect of PID 1's SIGKILL on the group `group` (process `family`) of `tid`. -/
inductive KillEff (k : KernelData) (group : ProcessId) (tid : Tid) (family : Process) : KernelData → Prop where
  | unchanged (why : (family.exitStatus.isSome || family.groupExit.isSome ||
      family.sharedPending.any (·.number == Signal.SIGKILL)) = true) : KillEff k group tid family k
  | queued (q : List Signal.Info) (kill : q.any (·.number == Signal.SIGKILL) = true) :
      KillEff k group tid family
        ((k.wakeForSignal group tid Signal.SIGKILL).1.modifyProcess group fun p => {p with sharedPending := q})
  | committed (q : List Signal.Info) (kill : q.any (·.number == Signal.SIGKILL) = true) :
      KillEff k group tid family
        (((k.wakeForSignal group tid Signal.SIGKILL).1.modifyProcess group fun p => {p with sharedPending := q}).modifyProcess
          group fun p => {p with groupExit := some (.killed Signal.SIGKILL false)})

theorem kill_effect_kill (raw : RawArguments) {ctx after : Context} {out : Outcome}
    {parent : Task} {group : ProcessId}
    (selected : ctx.kernel.current = some pid1) (present : ctx.kernel.task? pid1 = some parent)
    (owner : parent.process = .namespaceInit) (cap : parent.credentials.capabilities.kill = true)
    (groupAt : ctx.kernel.signalGroup? ⟨(raw.arg1.setWidth 32).toNat⟩ = some group)
    {family : Process} (groupFound : ctx.kernel.process? group = some family)
    (separate : group ≠ .namespaceInit)
    (sig : (raw.arg2.setWidth 32).toNat = Signal.SIGKILL)
    (positive : 0 < (raw.arg1.setWidth 32).toInt) (bounded : (raw.arg1.setWidth 32).toInt < pidMaxLimit)
    (ran : (Kill.execute raw).run ctx = .ok (out,after)) :
    ∃ n, out = .returns n ∧ KillEff ctx.kernel group ⟨(raw.arg1.setWidth 32).toNat⟩ family after.kernel := by
  have caller : ctx.kernel.currentTask? = some parent := by simp [KernelData.currentTask?, selected, present]
  have notSame : group ≠ parent.process := by simpa [owner] using separate
  have perm : ∀ r, (privconst% LinuxUser.Syscalls.Kill LinuxUser.Syscalls.Kill.permitted) parent.credentials r = true :=
    fun r => by
      change (_ || parent.credentials.capabilities.kill) = true
      simp [cap]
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
    cases hs : family.exitStatus with
    | some st =>
      simp only [hs, Option.isSome_some, Bool.or_true, Bool.true_or, ite_true, discard, action, allowed, queued,
        show Signal.SIGKILL ≠ Signal.SIGCONT by decide, show Signal.SIGKILL ≠ 0 by decide, perm,
        beq_eq_false_iff_ne.mpr notSame, bind, StateT.bind, pure, StateT.pure, Except.pure, Except.bind,
        Bool.not_true, Bool.and_false, Bool.false_eq_true, ite_false] at ran
      repeat' split at ran
      all_goals first | contradiction | (cases ran; exact ⟨_, rfl, .unchanged (by simp [hs])⟩)
    | none =>
    cases hg : family.groupExit with
    | some st =>
      simp only [hg, hs, Option.isSome_some, Option.isSome_none, Bool.or_true, ite_true, discard, action,
        allowed, queued, show Signal.SIGKILL ≠ Signal.SIGCONT by decide, show Signal.SIGKILL ≠ 0 by decide, perm,
        beq_eq_false_iff_ne.mpr notSame, bind, StateT.bind, pure, StateT.pure, Except.pure, Except.bind,
        Bool.not_true, Bool.and_false, Bool.false_eq_true, ite_false] at ran
      repeat' split at ran
      all_goals first | contradiction | (cases ran; exact ⟨_, rfl, .unchanged (by simp [hg])⟩)
    | none =>
    simp only [hg, hs, Option.isSome_none, Bool.or_false, discard, action, allowed, queued,
      show Signal.SIGKILL ≠ Signal.SIGCONT by decide, perm, Bool.not_true, Bool.and_false,
      show Signal.SIGKILL ≠ 0 by decide, beq_eq_false_iff_ne.mpr notSame, bind, StateT.bind,
      pure, StateT.pure, Except.pure, Except.bind, Bool.false_eq_true, ite_false] at ran
    cases woke : ctx.kernel.wakeForSignal group tid Signal.SIGKILL with
    | mk woken recipient =>
      have queue q kill := @KillEff.queued ctx.kernel group tid family q kill
      have commit q kill := @KillEff.committed ctx.kernel group tid family q kill
      simp only [woke] at queue commit
      dsimp only [tid] at woke
      simp only [woke, beq_eq_false_iff_ne.mpr notSame, Bool.false_eq_true, ite_false,
        modifyKernel, setKernel, get, getThe, MonadStateOf.get, StateT.get,
        modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, bind, StateT.bind,
        pure, StateT.pure, Except.pure, Except.bind] at ran
      cases recipient <;> simp only [Option.isSome_none, Option.isSome_some] at ran
      all_goals repeat' split at ran
      all_goals
        try simp only [allowed, queued, woke, beq_eq_false_iff_ne.mpr notSame,
          Bool.false_eq_true, ite_false, bind, StateT.bind, StateT.get, StateT.modifyGet,
          pure, StateT.pure, Except.pure, Except.bind] at ran
        repeat' split at ran
      all_goals first | contradiction |
        (cases ran; refine ⟨_, rfl, ?_⟩; first
          | exact .unchanged (by clear queue commit; simp_all)
          | exact queue _ (by clear queue commit; simp_all [Signal.Info.unqueued])
          | exact commit _ (by clear queue commit; simp_all [Signal.Info.unqueued]))

/-! ## The wake and the marked child -/

/-- `wakeForSignal` only raises shared-signal wakes and moves a group's signal target. -/
theorem wake_tables (k : KernelData) (pid : ProcessId) (tid : Tid) (sig : Nat) :
    (∀ t x, (k.wakeForSignal pid tid sig).1.task? t = some x → ∃ y, k.task? t = some y ∧ TaskStep y x) ∧
    (∀ q, ((k.wakeForSignal pid tid sig).1.process? q).map processSignalView =
      (k.process? q).map processSignalView) := by
  have up : ∀ y : Task, TaskStep y {y with sharedSignalWake := true} :=
    fun _ => ⟨rfl, rfl, fun live => ⟨live, fun _ => rfl⟩⟩
  have taskOf : ∀ (m : KernelData) (id t : Tid) (x : Task),
      (m.modifyTask id fun task => {task with sharedSignalWake := true}).task? t = some x →
        ∃ y, m.task? t = some y ∧ TaskStep y x :=
    fun m id t x hit => (RowFrame.modifyTask (k := m) (t := t) id _ up).task x hit
  unfold KernelData.wakeForSignal
  dsimp only [Id.run, pure, bind]
  repeat' split
  all_goals first
    | exact ⟨fun t x hit => ⟨x, hit, .refl x⟩, fun _ => rfl⟩
    | exact ⟨fun t x hit => taskOf k _ t x hit, fun _ => rfl⟩
    | refine ⟨fun t x hit => taskOf _ _ t x hit, fun q => ?_⟩
      change ((k.modifyProcess pid _).process? q).map processSignalView = _
      rw [Procs.process?_modifyProcess]
      split
      · rename_i eq
        subst eq
        rw [Option.map_map]
        rfl
      · rfl

/-- A marked kernel whose tasks and leader statuses follow `k`'s keeps `KillAt`. -/
theorem KillAt.of_marked {base k u : KernelData} {t : Tid} (h : KillAt base t k)
    (tasks : ∀ y, u.task? t = some y → ∃ y0, k.task? t = some y0 ∧ TaskStep y0 y)
    (leader : ∀ p, u.process? t.toProcessId = some p → ∃ q, k.process? t.toProcessId = some q ∧
      p.leaderExitStatus = q.leaderExitStatus)
    (marked : Marked u t) : KillAt base t u where
  keep := h.keep.trans ⟨fun _ => marked, fun _ _ => marked⟩
  row y hy := by
    obtain ⟨y0, f0, step⟩ := tasks y hy
    obtain ⟨proc, blk, lv⟩ := h.row y0 f0
    refine ⟨step.1.trans proc, by rw [step.2.1]; exact blk, fun live p hp => ?_⟩
    obtain ⟨q, hq, eq⟩ := leader p hp
    exact eq.trans (lv (step.2.2 live).1 q hq)

theorem Marked.of_tables {k u : KernelData} {t : Tid} (old : Marked k t) (tasks : u.tasks = k.tasks)
    (procs : u.processes = k.processes) : Marked u t := by
  intro x hx live
  have hx' : k.task? t = some x := by simpa only [KernelData.task?, tasks] using hx
  obtain ⟨w, p, hp, rest⟩ := old x hx' live
  exact ⟨w, p, by simpa only [KernelData.process?, procs] using hp, rest⟩

/-- A SIGKILL queued in `t`'s group with the wake of `t` marks `t`. -/
private theorem marks_of {base k u : KernelData} {t : Tid} {x : Task} {family : Process}
    {q : List Signal.Info} (m : KillAt base t k) (found : k.task? t = some x)
    (groupFound : k.process? t.toProcessId = some family)
    (tasks : u.tasks = (k.wakeForSignal t.toProcessId t Signal.SIGKILL).1.tasks) (F : Process → Process)
    (proc : u.process? t.toProcessId =
      ((k.wakeForSignal t.toProcessId t Signal.SIGKILL).1.process? t.toProcessId).map F)
    (pending : ∀ p, (F p).sharedPending = q) (leader : ∀ p, (F p).leaderExitStatus = p.leaderExitStatus)
    (kill : q.any (·.number == Signal.SIGKILL) = true) : KillAt base t u ∧ Marked u t := by
  obtain ⟨wt, wp⟩ := wake_tables k t.toProcessId t Signal.SIGKILL
  generalize hw : (k.wakeForSignal t.toProcessId t Signal.SIGKILL).1 = w at tasks proc wt wp
  have onW : ∀ y, u.task? t = some y → w.task? t = some y := by
    intro y hy
    simpa only [KernelData.task?, tasks] using hy
  have view := wp t.toProcessId
  rw [groupFound] at view
  obtain ⟨pw, hpw, same⟩ : ∃ pw, w.process? t.toProcessId = some pw ∧
      processSignalView pw = processSignalView family := by
    cases hp : w.process? t.toProcessId with
    | none => rw [hp] at view; cases view
    | some pw => rw [hp] at view; exact ⟨pw, rfl, Option.some.inj view⟩
  have upro : u.process? t.toProcessId = some (F pw) := by rw [proc, hpw]; rfl
  have marked : Marked u t := by
    intro y hy live
    obtain ⟨y0, f0, step⟩ := wt t y (onW y hy)
    rw [found] at f0
    cases f0
    obtain ⟨member, unblocked, _⟩ := m.row x found
    have wl := wake_leader found member (step.2.2 live).1 unblocked groupFound
    rw [hw] at wl
    have hy' := onW y hy
    rw [wl, task?_modifyTask] at hy'
    split at hy'
    · rw [found] at hy'
      cases hy'
      refine ⟨rfl, F pw, ?_, ?_⟩
      · show u.process? x.process = _
        rw [member]
        exact upro
      · obtain ⟨i, mem, eq⟩ := List.any_eq_true.mp kill
        exact ⟨i, (pending pw) ▸ mem, beq_iff_eq.mp eq⟩
    · rename_i ne
      exact absurd rfl ne
  refine ⟨KillAt.of_marked m (fun y hy => wt t y (onW y hy)) (fun p hp => ?_) marked, marked⟩
  rw [upro] at hp
  cases hp
  exact ⟨family, groupFound, (leader pw).trans (congrArg (fun v => v.2.2) same)⟩

/-- The kill effect on `t`'s group: unchanged for a reason, or `KillAt` with `t` marked. -/
theorem KillEff.marks {base k u : KernelData} {t : Tid} {x : Task} {family : Process}
    (m : KillAt base t k) (found : k.task? t = some x) (groupFound : k.process? t.toProcessId = some family)
    (eff : KillEff k t.toProcessId t family u) :
    (u = k ∧ (family.exitStatus.isSome || family.groupExit.isSome ||
      family.sharedPending.any (·.number == Signal.SIGKILL)) = true) ∨ (KillAt base t u ∧ Marked u t) := by
  cases eff with
  | unchanged why => exact .inl ⟨rfl, why⟩
  | queued q kill =>
    refine .inr (marks_of m found groupFound rfl (fun p => {p with sharedPending := q}) ?_ (fun _ => rfl)
      (fun _ => rfl) kill)
    simp only [Procs.process?_modifyProcess, ↓reduceIte]
  | committed q kill =>
    refine .inr (marks_of m found groupFound rfl
      (fun p => {{p with sharedPending := q} with groupExit := some (.killed Signal.SIGKILL false)}) ?_
      (fun _ => rfl) (fun _ => rfl) kill)
    simp only [Procs.process?_modifyProcess, ↓reduceIte, Option.map_map]
    rfl

/-! ## PID 1's kill -/

/-- `stillAlive` as kernel facts. -/
def KillAlive (k : KernelData) (t : Tid) : Prop :=
  (∃ x, k.task? t = some x ∧ x.exitWork = none) ∧
    ∃ p, k.process? t.toProcessId = some p ∧ p.groupExit = none ∧ p.exitStatus = none

theorem killAlive_of_alive {t : Tid} {s : KernelState} (alive : Alive t s = true) : KillAlive s.external t := by
  have a : ((s.external.task? t).any (fun t => t.exitWork.isNone) &&
      (s.external.process? t.toProcessId).any
        (fun p => p.groupExit.isNone && p.exitStatus.isNone && p.leaderExitStatus.isNone)) = true := alive
  cases ht : s.external.task? t with
  | none => simp [ht] at a
  | some x =>
    cases hp : s.external.process? t.toProcessId with
    | none => simp [ht, hp] at a
    | some p =>
      simp only [ht, hp, Option.any_some, Bool.and_eq_true, Option.isNone_iff_eq_none] at a
      exact ⟨⟨x, ht, a.1⟩, p, hp, a.2.1.1, a.2.1.2⟩

/-- PID 1's kill (62) keeps `KillAt` for the present child `tid`, and marks it if it was alive.
`pid1Cred` is PID 1's credentials at the pending call (site fact; main-proof supplier
`Sub.KfFields.Pid1Credentials.of_prefix`). -/
theorem kill_kill {h s w answers r} {base : KernelData} {tid : Tid} (inv : Invariant installed h s w)
    (mi : MachineInv s) (m : KillAt base tid s.external) (present : (s.external.task? tid).isSome = true)
    (other : tid ≠ pid1)
    (pid1Cred : ∀ call : KernelData.PendingSyscall s.external pid1, call.task.credentials = Credentials.initCred)
    (p : KernelData.PendingSyscall s.external pid1) (number : (Engine.syscallNumber p.entry.context).toNat = 62)
    (ran : Syscalls.execute s.external 62 (Engine.syscallArguments p.entry.context) answers (Engine.cpuInfo P) = .ok r) :
    KillAt base tid r.kernel ∧ (KillAlive s.external tid → Marked r.kernel tid) := by
  let args := Engine.syscallArguments p.entry.context
  obtain ⟨selected, presentP, phase⟩ := pendingSyscall_lookup p
  obtain ⟨active, sig⟩ := inv.endpoint.refined.kill.pending p.task p.entry presentP (.inl phase) number
  obtain ⟨_, _, childTid, _, _, _, _, lo, hi, idArg, groupAt, family, groupFound, _⟩ := active
  obtain ⟨_, facts⟩ := mi.procs
  have same : childTid = tid := by
    have inTasks : tid ∈ s.external.tasks := Std.TreeMap.mem_iff_isSome_getElem?.mpr present
    have inGroups : childTid.toProcessId ∈ s.external.processes :=
      Std.TreeMap.mem_iff_isSome_getElem?.mpr (Option.isSome_of_eq_some groupFound)
    rcases facts.domain.task tid inTasks with eq | known
    · exact absurd eq other
    · rcases facts.domain.group _ inGroups with init | grouped
      · have v := congrArg ProcessId.val init
        change childTid.val = 1 at v
        omega
      · rw [← known] at grouped
        have v := congrArg ProcessId.val (Option.some.inj grouped)
        change childTid.val = tid.val at v
        cases childTid; cases tid; exact congrArg Tid.mk v
  subst same
  have decoded : (⟨(args.arg1.setWidth 32).toNat⟩ : Tid) = childTid := by
    simpa only [args, idArg] using Contracts.Attempt.setWidth_tid hi
  have idNat : (args.arg1.setWidth 32).toNat = childTid.val := congrArg Tid.val decoded
  have repr : 2 * (args.arg1.setWidth 32).toNat < 2^32 := by
    rw [idNat]
    change childTid.val < 2^22 at hi
    omega
  have idInt := BitVec.toInt_eq_toNat_of_lt repr
  obtain ⟨parent, lookup, owner, _⟩ := inv.endpoint.pid1Process.task
  obtain rfl := Option.some.inj (lookup.symm.trans presentP)
  have cap : p.task.credentials.capabilities.kill = true := by rw [pid1Cred p]; decide
  obtain ⟨x, found⟩ := Option.isSome_iff_exists.mp present
  refine (Walk.dispatch_rel (R := fun u => KillAt base childTid u ∧ (KillAlive s.external childTid → Marked u childTid))
    (post := fun _ => True) (handler := Kill.execute) rfl ?_ ?_ ran).1
  · intro last out body
    obtain ⟨_, _, eff⟩ := kill_effect_kill args
      (ctx := {kernel := s.external, answers, cpu := Engine.cpuInfo P}) selected presentP owner cap
      (group := childTid.toProcessId) (by simpa only [decoded] using groupAt) groupFound
      (by intro eq; have v := congrArg ProcessId.val eq; change childTid.val = 1 at v; omega)
      (by change ((Engine.syscallArguments p.entry.context).arg2.setWidth 32).toNat = _; rw [sig]; rfl)
      (by rw [idInt, idNat]; omega) (by rw [idInt, idNat]; exact_mod_cast hi) body
    rw [decoded] at eff
    refine ⟨?_, trivial⟩
    rcases KillEff.marks m found groupFound eff with ⟨eq, why⟩ | ⟨kept, marked⟩
    · refine ⟨eq ▸ m, fun ⟨⟨y, hy, ylive⟩, q, hq, qg, qs⟩ => ?_⟩
      rw [groupFound] at hq
      cases hq
      rw [found] at hy
      cases hy
      simp only [qs, qg, Option.isSome_none, Bool.false_or] at why
      obtain ⟨i, mem, num⟩ := List.any_eq_true.mp why
      have dying := mi.masks.2 childTid x family found groupFound ylive qg i (.inr mem) (beq_iff_eq.mp num)
      let killedBy : ExitStatus → Bool := fun st => match st with
        | .killed sig _ => sig == Signal.SIGKILL
        | _ => false
      change ((s.external.process? childTid.toProcessId).any
          (fun q => q.groupExit.any killedBy || q.exitStatus.any killedBy) ||
        (s.external.task? childTid).any (fun t => t.exitWork.any (fun work => killedBy work.status))) = true at dying
      simp [groupFound, found, ylive, qg, qs] at dying
    · exact ⟨kept, fun _ => marked⟩
  · intro mid u old q
    exact ⟨old.1.tables q.tasks q.processes, fun a => (old.2 a).of_tables q.tasks q.processes⟩

end ProvableZdr.Gate.Proof.KfSigkill
