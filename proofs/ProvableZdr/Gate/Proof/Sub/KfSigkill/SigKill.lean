import ProvableZdr.Gate.Proof.Sub.KfSigkill.SigHandlers
import ProvableZdr.Gate.Contracts.Sink.Kill

/-! # `SigStep` through PID 1's `kill` of the child (62)

`kill_child_effect_q` is `Contracts.Sink.kill_child_effect` (a copy of its proof) with a stronger
conclusion: the new shared queue holds old entries and SIGKILL only, and a queued or committed
SIGKILL finds the group with no committed exit. -/

namespace ProvableZdr.Gate.Proof.KfSigkill
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls LinuxUserProofs Contracts.Sink

set_option quotPrecheck false

/-- `Contracts.Sink.ChildKillEffect` with the new queue's entries and the group's prior exit. -/
inductive KillQ (k : KernelData) (group : ProcessId) (tid : Tid) : KernelData → Prop where
  | unchanged : KillQ k group tid k
  | queued (q : List Signal.Info)
      (hq : ∀ i ∈ q, (∃ p, k.process? group = some p ∧ i ∈ p.sharedPending) ∨ i.number = Signal.SIGKILL)
      (fresh : ∀ p, k.process? group = some p → p.groupExit = none)
      (noRecipient : (k.wakeForSignal group tid Signal.SIGKILL).2 = none) :
      KillQ k group tid
        ((k.wakeForSignal group tid Signal.SIGKILL).1.modifyProcess group fun p => {p with sharedPending := q})
  | committed (q : List Signal.Info)
      (hq : ∀ i ∈ q, (∃ p, k.process? group = some p ∧ i ∈ p.sharedPending) ∨ i.number = Signal.SIGKILL)
      (fresh : ∀ p, k.process? group = some p → p.groupExit = none) :
      KillQ k group tid
        (((k.wakeForSignal group tid Signal.SIGKILL).1.modifyProcess group fun p => {p with sharedPending := q}).modifyProcess
          group fun p => {p with groupExit := some (.killed Signal.SIGKILL false)})

/-- `KillQ` with each new entry of the queue exact: `Kill.execute` queues
`Signal.Info.unqueued Signal.SIGKILL`, the entry `SendSignal.queueEntry` gives SIGKILL. -/
inductive KillQx (k : KernelData) (group : ProcessId) (tid : Tid) : KernelData → Prop where
  | unchanged : KillQx k group tid k
  | queued (q : List Signal.Info)
      (hq : ∀ i ∈ q, (∃ p, k.process? group = some p ∧ i ∈ p.sharedPending) ∨
        i = Signal.Info.unqueued Signal.SIGKILL)
      (fresh : ∀ p, k.process? group = some p → p.groupExit = none)
      (noRecipient : (k.wakeForSignal group tid Signal.SIGKILL).2 = none) :
      KillQx k group tid
        ((k.wakeForSignal group tid Signal.SIGKILL).1.modifyProcess group fun p => {p with sharedPending := q})
  | committed (q : List Signal.Info)
      (hq : ∀ i ∈ q, (∃ p, k.process? group = some p ∧ i ∈ p.sharedPending) ∨
        i = Signal.Info.unqueued Signal.SIGKILL)
      (fresh : ∀ p, k.process? group = some p → p.groupExit = none) :
      KillQx k group tid
        (((k.wakeForSignal group tid Signal.SIGKILL).1.modifyProcess group fun p => {p with sharedPending := q}).modifyProcess
          group fun p => {p with groupExit := some (.killed Signal.SIGKILL false)})

theorem KillQx.toKillQ {k : KernelData} {group : ProcessId} {tid : Tid} {u : KernelData} :
    KillQx k group tid u → KillQ k group tid u
  | .unchanged => .unchanged
  | .queued q hq fresh noRecipient =>
    .queued q (fun i mem => (hq i mem).imp_right (congrArg Signal.Info.number)) fresh noRecipient
  | .committed q hq fresh =>
    .committed q (fun i mem => (hq i mem).imp_right (congrArg Signal.Info.number)) fresh

theorem kill_child_effect_qx (raw : RawArguments) {ctx after : Context} {out : Outcome}
    {parent : Task} {group : ProcessId}
    (selected : ctx.kernel.current = some pid1) (present : ctx.kernel.task? pid1 = some parent)
    (owner : parent.process = .namespaceInit)
    (groupAt : ctx.kernel.signalGroup? ⟨(raw.arg1.setWidth 32).toNat⟩ = some group)
    {family : Process} (groupFound : ctx.kernel.process? group = some family)
    (separate : group ≠ .namespaceInit)
    (sig : (raw.arg2.setWidth 32).toNat = Signal.SIGKILL)
    (positive : 0 < (raw.arg1.setWidth 32).toInt) (bounded : (raw.arg1.setWidth 32).toInt < pidMaxLimit)
    (ran : (Kill.execute raw).run ctx = .ok (out,after)) :
    ∃ n, out = .returns n ∧ KillQx ctx.kernel group ⟨(raw.arg1.setWidth 32).toNat⟩ after.kernel ∧
      after.events = ctx.events := by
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
    cases hg : family.groupExit with
    | some st =>
      simp only [hg, Option.isSome_some, Bool.or_true, ite_true, discard, action, allowed, queued,
        show Signal.SIGKILL ≠ Signal.SIGCONT by decide, show Signal.SIGKILL ≠ 0 by decide,
        beq_eq_false_iff_ne.mpr notSame, bind, StateT.bind, pure, StateT.pure, Except.pure, Except.bind,
        Bool.false_eq_true, ite_false] at ran
      repeat' split at ran
      all_goals first | contradiction | (cases ran; exact ⟨_, rfl, .unchanged, rfl⟩)
    | none =>
    have fresh : ∀ p, ctx.kernel.process? group = some p → p.groupExit = none := by
      intro p hp; rw [groupFound] at hp; cases hp; exact hg
    have qmem : ∀ (q : List Signal.Info),
        (∀ i ∈ q, i ∈ family.sharedPending ∨ i = Signal.Info.unqueued Signal.SIGKILL) →
        ∀ i ∈ q, (∃ p, ctx.kernel.process? group = some p ∧ i ∈ p.sharedPending) ∨
          i = Signal.Info.unqueued Signal.SIGKILL :=
      fun q h i mem => (h i mem).elim (fun m => .inl ⟨family, groupFound, m⟩) .inr
    simp only [hg, Option.isSome_none, Bool.or_false, discard, action, allowed, queued, show Signal.SIGKILL ≠ Signal.SIGCONT by decide,
      show Signal.SIGKILL ≠ 0 by decide, beq_eq_false_iff_ne.mpr notSame, bind, StateT.bind,
      pure, StateT.pure, Except.pure, Except.bind, Bool.false_eq_true, ite_false] at ran
    cases woke : ctx.kernel.wakeForSignal group tid Signal.SIGKILL with
    | mk woken recipient =>
      have queue q hq := @KillQx.queued ctx.kernel group tid q hq fresh
      have commit q hq := @KillQx.committed ctx.kernel group tid q hq fresh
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
        (cases ran; refine ⟨_, rfl, ?_, rfl⟩; first
          | exact .unchanged
          | exact queue _ (qmem _ (fun i mem => .inl mem)) rfl
          | exact queue _ (qmem _ (by intro i mem; simpa only [List.mem_append, List.mem_singleton] using mem)) rfl
          | exact commit _ (qmem _ (fun i mem => .inl mem))
          | exact commit _ (qmem _ (by intro i mem; simpa only [List.mem_append, List.mem_singleton] using mem)))

/-- `Contracts.Sink.kill_child_effect` with the stronger conclusion `KillQ`. -/
theorem kill_child_effect_q (raw : RawArguments) {ctx after : Context} {out : Outcome}
    {parent : Task} {group : ProcessId}
    (selected : ctx.kernel.current = some pid1) (present : ctx.kernel.task? pid1 = some parent)
    (owner : parent.process = .namespaceInit)
    (groupAt : ctx.kernel.signalGroup? ⟨(raw.arg1.setWidth 32).toNat⟩ = some group)
    {family : Process} (groupFound : ctx.kernel.process? group = some family)
    (separate : group ≠ .namespaceInit)
    (sig : (raw.arg2.setWidth 32).toNat = Signal.SIGKILL)
    (positive : 0 < (raw.arg1.setWidth 32).toInt) (bounded : (raw.arg1.setWidth 32).toInt < pidMaxLimit)
    (ran : (Kill.execute raw).run ctx = .ok (out,after)) :
    ∃ n, out = .returns n ∧ KillQ ctx.kernel group ⟨(raw.arg1.setWidth 32).toNat⟩ after.kernel ∧
      after.events = ctx.events := by
  obtain ⟨n, ret, effect, events⟩ :=
    kill_child_effect_qx raw selected present owner groupAt groupFound separate sig positive bounded ran
  exact ⟨n, ret, effect.toKillQ, events⟩



/-! ## The kill block -/

theorem threadsFrom_mem {k : KernelData} {pid : ProcessId} {start : Tid} {x : Tid × Task}
    (mem : x ∈ (privconst% LinuxUser.Signal.Pending LinuxUser.KernelData.threadsFrom) k pid start) :
    k.task? x.1 = some x.2 ∧ x.2.process = pid := by
  rw [InitSame.threads_from_eq] at mem
  apply InitSame.threadsInOrder_mem
  rcases List.mem_append.mp mem with a | a
  · exact (List.dropWhile_sublist _).subset a
  · exact (List.takeWhile_sublist _).subset a

/-- `wakeForSignal` raises one wake flag, on a task of `pid`, and keeps every signal view. -/
theorem wake_parts (k : KernelData) (pid : ProcessId) (tid : Tid) (sig : Nat) :
    (∀ x, ((k.wakeForSignal pid tid sig).1.task? x).map rowNoWake = (k.task? x).map rowNoWake) ∧
    (∀ x t, (k.wakeForSignal pid tid sig).1.task? x = some t → t.sharedSignalWake = true →
      (∃ t0, k.task? x = some t0 ∧ t0.sharedSignalWake = true) ∨ t.process = pid) ∧
    (∀ x, ((k.wakeForSignal pid tid sig).1.process? x).map processSignalView =
      (k.process? x).map processSignalView) := by
  have one (g : KernelData) (tasks : g.task? = k.task?)
      (procs : ∀ x, (g.process? x).map processSignalView = (k.process? x).map processSignalView)
      (t : Tid) (hit : ∀ t0, k.task? t = some t0 → t0.process = pid) :
      (∀ x, ((g.modifyTask t fun task => {task with sharedSignalWake := true}).task? x).map rowNoWake =
        (k.task? x).map rowNoWake) ∧
      (∀ x t', (g.modifyTask t fun task => {task with sharedSignalWake := true}).task? x = some t' →
        t'.sharedSignalWake = true →
        (∃ t0, k.task? x = some t0 ∧ t0.sharedSignalWake = true) ∨ t'.process = pid) ∧
      (∀ x, ((g.modifyTask t fun task => {task with sharedSignalWake := true}).process? x).map
        processSignalView = (k.process? x).map processSignalView) := by
    refine ⟨fun x => ?_, fun x t' found wk => ?_, fun x => procs x⟩
    · rw [task?_modifyTask, tasks]
      split
      · subst x; cases k.task? t <;> rfl
      · rfl
    · rw [task?_modifyTask, tasks] at found
      split at found
      · subst x
        obtain ⟨t0, was, rfl⟩ := Option.map_eq_some_iff.mp found
        exact .inr (hit t0 was)
      · exact .inl ⟨t', found, wk⟩
  have same : (∀ x, (k.task? x).map rowNoWake = (k.task? x).map rowNoWake) ∧
      (∀ x t, k.task? x = some t → t.sharedSignalWake = true →
        (∃ t0, k.task? x = some t0 ∧ t0.sharedSignalWake = true) ∨ t.process = pid) ∧
      (∀ x, (k.process? x).map processSignalView = (k.process? x).map processSignalView) :=
    ⟨fun _ => rfl, fun x t found wk => .inl ⟨t, found, wk⟩, fun _ => rfl⟩
  unfold KernelData.wakeForSignal
  simp only [Id.run]
  split
  · split
    · rename_i wants
      refine one k rfl (fun _ => rfl) tid (fun t0 was => ?_)
      rw [was] at wants
      simp only [Option.any_some, Bool.and_eq_true, beq_iff_eq] at wants
      exact wants.1
    · split
      · rename_i chosen task found
        have mem := threadsFrom_mem (List.mem_of_find?_eq_some found)
        refine one (k.modifyProcess pid fun p => {p with signalTarget := some chosen}) rfl (fun x => ?_)
          chosen (fun t0 was => ?_)
        · rw [SigStep.process?_modifyProcess']
          split
          · subst x; cases k.process? pid <;> rfl
          · rfl
        · rw [mem.1] at was; cases was; exact mem.2
      · exact same
  · exact same

/-- A block that raises wake flags on tasks of `pid` only, adds an unqueued SIGKILL to `pid`'s shared queue,
and commits `pid` (which had no committed exit), keeping every other signal view. -/
theorem killBlock {owner : Tid} {k u : KernelData} {pid : ProcessId}
    (rows : ∀ x, (u.task? x).map rowNoWake = (k.task? x).map rowNoWake)
    (woken : ∀ x t, u.task? x = some t → t.sharedSignalWake = true →
      (∃ t0, k.task? x = some t0 ∧ t0.sharedSignalWake = true) ∨ t.process = pid)
    (others : ∀ x, x ≠ pid → (u.process? x).map processSignalView = (k.process? x).map processSignalView)
    (target : ∀ p, u.process? pid = some p → ∃ old, k.process? pid = some old ∧
      (∀ i ∈ p.sharedPending, i ∈ old.sharedPending ∨ i = Signal.Info.unqueued Signal.SIGKILL) ∧
      p.leaderExitStatus = old.leaderExitStatus ∧ old.groupExit = none ∧
      ∃ st, p.groupExit = some st ∧ Contracts.Attempt.StatusRange st)
    (present : (u.process? pid).isSome = (k.process? pid).isSome)
    (exists_p : (k.process? pid).isSome = true) : SigStep owner k u := by
  have back {x t} (found : u.task? x = some t) : ∃ t0, k.task? x = some t0 ∧ rowNoWake t = rowNoWake t0 := by
    have same := rows x
    cases prev : k.task? x with
    | none => simp [found, prev] at same
    | some t0 => exact ⟨t0, rfl, by simpa [found, prev] using same⟩
  have presentT (x) : (u.task? x).isSome = (k.task? x).isSome := by
    have := congrArg Option.isSome (rows x); simpa only [Option.isSome_map] using this
  have presentG (x) : (u.process? x).isSome = (k.process? x).isSome := by
    by_cases h : x = pid
    · subst h; exact present
    · have := congrArg Option.isSome (others x h); simpa only [Option.isSome_map] using this
  have killed : KilledAt u pid := by
    obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp (present ▸ exists_p)
    obtain ⟨_, _, _, _, _, st, g, _⟩ := target p hp
    exact ⟨st, by simp [hp, g]⟩
  have otherView {x} (ne : x ≠ pid) {p} (found : u.process? x = some p) :
      ∃ old, k.process? x = some old ∧ processSignalView p = processSignalView old := by
    have same := others x ne
    cases prev : k.process? x with
    | none => simp [found, prev] at same
    | some old => exact ⟨old, rfl, by simpa [found, prev] using same⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q t _ found i mem
    obtain ⟨t0, was, eq⟩ := back found
    simp only [rowNoWake, Prod.mk.injEq] at eq
    exact .inl ⟨t0, was, eq.2.2.1 ▸ mem⟩
  · intro x p _ found i mem
    by_cases h : x = pid
    · subst h
      obtain ⟨old, was, sh, _, _, _⟩ := target p found
      rcases sh i mem with o | n
      · exact .inl ⟨old, was, o⟩
      · exact .inr ⟨n, killed⟩
    · obtain ⟨old, was, eq⟩ := otherView h found
      simp only [processSignalView, Prod.mk.injEq] at eq
      exact .inl ⟨old, was, eq.1 ▸ mem⟩
  · intro q t _ found wk
    rcases woken q t found wk with o | e
    · exact .inl o
    · exact .inr (.inl (e ▸ killed))
  · intro q t old _ found was
    obtain ⟨t0, was', eq⟩ := back found
    rw [was] at was'; cases was'
    simp only [rowNoWake, Prod.mk.injEq] at eq
    exact eq.2.2.2.1
  · rintro q e w _ ⟨t, found, ph⟩
    obtain ⟨t0, was, eq⟩ := back found
    simp only [rowNoWake, Prod.mk.injEq] at eq
    exact .inl ⟨t0, was, eq.2.2.2.2 ▸ ph⟩
  · intro x st h pres
    obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp pres
    by_cases hx : x = pid
    · subst hx
      obtain ⟨old, was, _, _, fresh, _⟩ := target p hp
      simp [was, fresh] at h
    · obtain ⟨old, was, eq⟩ := otherView hx hp
      simp only [processSignalView, Prod.mk.injEq] at eq
      simpa [hp, eq.2.1, was] using h
  · intro q t old found was
    obtain ⟨t0, was', eq⟩ := back found
    rw [was] at was'; cases was'
    simp only [rowNoWake, Prod.mk.injEq] at eq
    exact eq.1
  · intro q t old found was h
    obtain ⟨t0, was', eq⟩ := back found
    rw [was] at was'; cases was'
    simp only [rowNoWake, Prod.mk.injEq] at eq
    rw [eq.1, presentG]; exact h
  · intro q t old found was h
    obtain ⟨t0, was', eq⟩ := back found
    rw [was] at was'; cases was'
    simp only [rowNoWake, Prod.mk.injEq] at eq
    rw [eq.2.1]; exact h
  · intro r
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro q t found i mem
      obtain ⟨t0, was, eq⟩ := back found
      simp only [rowNoWake, Prod.mk.injEq] at eq
      exact r.pending q t0 was i (eq.2.2.1 ▸ mem)
    · intro q t w found work
      obtain ⟨t0, was, eq⟩ := back found
      simp only [rowNoWake, Prod.mk.injEq] at eq
      exact r.work q t0 w was (eq.2.1 ▸ work)
    · intro x p found i mem
      by_cases h : x = pid
      · subst h
        obtain ⟨old, was, sh, _, _, _⟩ := target p found
        rcases sh i mem with o | n
        · exact r.shared _ old was i o
        · rw [n]; exact SigStep.kill_range
      · obtain ⟨old, was, eq⟩ := otherView h found
        simp only [processSignalView, Prod.mk.injEq] at eq
        exact r.shared x old was i (eq.1 ▸ mem)
    · intro x p st found g
      by_cases h : x = pid
      · subst h
        obtain ⟨old, was, _, _, _, st', g', range⟩ := target p found
        rw [g'] at g; cases g; exact range
      · obtain ⟨old, was, eq⟩ := otherView h found
        simp only [processSignalView, Prod.mk.injEq] at eq
        exact r.group x old st was (eq.2.1 ▸ g)
    · intro x p st found l
      by_cases h : x = pid
      · subst h
        obtain ⟨old, was, _, le, _⟩ := target p found
        exact r.leader _ old st was (le ▸ l)
      · obtain ⟨old, was, eq⟩ := otherView h found
        simp only [processSignalView, Prod.mk.injEq] at eq
        exact r.leader x old st was (eq.2.2 ▸ l)
  · intro q h; rw [← presentT]; exact h
  · intro x h; rw [← presentG]; exact h

end ProvableZdr.Gate.Proof.KfSigkill
