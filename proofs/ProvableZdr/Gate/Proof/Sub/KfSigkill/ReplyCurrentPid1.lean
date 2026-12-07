import ProvableZdr.Gate.Proof.Sub.KfSigkill.ReplyCurrentWalk
import ProvableZdr.Gate.Proof.Sub.KfSigkill.ReplyCurrentLive
import ProvableZdr.Gate.Proof.Sub.KfSigkill.SigFork

/-! # PID 1's `fork` (57) and `kill` (62) for `ResumeKillStep`

* `fork_rk`: a fork adds one task and one group under a fresh PID, so the present child's rows stay
  (the lookups are those of the parent's `fork_pub`/`fork_kill`).
* `kill_rk`: `kill_effect_r` is the parent's `kill_child_effect_q` (a copy of its proof) recording,
  for a commit, that the group had a recipient. A recipient of the child's group is the child, live;
  with the group fresh the child is alive (`aliveK`). So a `kill` that is not of the live child leaves
  the group unchanged or only queued, and the child's fields stay. -/

namespace ProvableZdr.Gate.Proof.KfSigkill
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls LinuxUserProofs Contracts.Sink

private theorem group_eq_of_compare {a b : ProcessId} (eq : compare a b = .eq) : a = b := by
  obtain ⟨a⟩ := a
  obtain ⟨b⟩ := b
  simp only [Ord.compare, instOrdProcessId.ord, Ordering.then_eq] at eq
  exact congrArg ProcessId.mk (Std.LawfulEqCmp.eq_of_compare (cmp := compare) eq)

/-- PID 1's fork keeps the present child's rows. -/
theorem fork_rk {tid : Tid} {base : KernelData} {s : KernelState} {args answers cpu r} (mi : MachineInv s)
    (m : ResumeKillStep tid base s.external) (present : (s.external.process? tid.toProcessId).isSome = true)
    (selected : s.external.current = some pid1)
    (dispatched : Syscalls.execute s.external 57 args answers cpu = .ok r) : ResumeKillStep tid base r.kernel := by
  obtain ⟨_, v, last, ran, same, _⟩ := ForkRows.result_raw mi selected dispatched
  rw [same]
  rcases fork_result_bounds _ _ _ ran with err | ⟨lo, hi⟩
  · rw [fork_nonpositive_keeps_kernel selected (Int.le_of_lt err) ran]
    exact m
  obtain ⟨rest, packet, fresh⟩ := fork_answer_of_positive selected (by omega) ran
  obtain ⟨parent, entry, group, space, files, fs, caller, pending, proc, vm, table, context, spec⟩ :=
    fork_success_lookups ran
  let n := v.toInt.toNat
  have positive : 1 < n := by dsimp [n]; omega
  have small : n < pidMaxLimit := by dsimp [n]; omega
  obtain ⟨child, g, rows⟩ := Procs.fork_allocation_rows
    (c := {kernel := s.external, answers, cpu}) selected caller pending proc vm table context spec
    packet positive small fresh ran
  have neG : (⟨n⟩ : Tid).toProcessId ≠ tid.toProcessId := by
    intro eq
    have grp : (s.external.signalGroup? ⟨n⟩).isSome = true := by
      unfold KernelData.signalGroup?
      cases ht : s.external.task? ⟨n⟩ with
      | some x => rfl
      | none =>
        have mem : (⟨n⟩ : Tid).toProcessId ∈ s.external.processes := by
          rw [eq]
          change (s.external.processes.get? tid.toProcessId).isSome = true at present
          simpa using present
        simp [Std.TreeMap.contains_iff_mem.mpr mem]
    have used : s.external.pidInUse ⟨n⟩ = true := by
      unfold KernelData.pidInUse
      rw [grp, Bool.true_or]
    have notUsed : s.external.pidInUse ⟨n⟩ = false := fresh
    rw [used] at notUsed
    cases notUsed
  have ne : (⟨n⟩ : Tid) ≠ tid := fun eq => neG (by rw [eq])
  apply m.trans
  apply ResumeKillStep.of_views
  · intro p hit
    refine ⟨p, ?_, rfl, rfl⟩
    simp only [KernelData.process?, rows.groups, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert] at hit ⊢
    split at hit
    · rename_i h
      exact absurd (group_eq_of_compare h) neG
    · exact hit
  · rw [rows.task?_eq]
    split
    · rename_i h
      exact absurd h ne
    · split
      · -- PID 1's settled row (`forkSettled`) keeps its group and exit work.
        rw [Option.map_map]; rfl
      · rfl

/-- `KillQ` with the recipient of a commit. -/
inductive KillR (k : KernelData) (group : ProcessId) (tid : Tid) : KernelData → Prop where
  | unchanged : KillR k group tid k
  | queued (q : List Signal.Info) :
      KillR k group tid
        ((k.wakeForSignal group tid Signal.SIGKILL).1.modifyProcess group fun p => {p with sharedPending := q})
  | committed (q : List Signal.Info)
      (fresh : ∀ p, k.process? group = some p → p.groupExit = none)
      (recipient : ∃ x, (k.wakeForSignal group tid Signal.SIGKILL).2 = some x) :
      KillR k group tid
        (((k.wakeForSignal group tid Signal.SIGKILL).1.modifyProcess group fun p => {p with sharedPending := q}).modifyProcess
          group fun p => {p with groupExit := some (.killed Signal.SIGKILL false)})

/-- Copy of the parent's `kill_child_effect_q` (itself `Contracts.Sink.kill_child_effect`'s proof),
with `KillR`. -/
theorem kill_effect_r (raw : RawArguments) {ctx after : Context} {out : Outcome}
    {parent : Task} {group : ProcessId}
    (selected : ctx.kernel.current = some pid1) (present : ctx.kernel.task? pid1 = some parent)
    (owner : parent.process = .namespaceInit)
    (groupAt : ctx.kernel.signalGroup? ⟨(raw.arg1.setWidth 32).toNat⟩ = some group)
    {family : Process} (groupFound : ctx.kernel.process? group = some family)
    (separate : group ≠ .namespaceInit)
    (sig : (raw.arg2.setWidth 32).toNat = Signal.SIGKILL)
    (positive : 0 < (raw.arg1.setWidth 32).toInt) (bounded : (raw.arg1.setWidth 32).toInt < pidMaxLimit)
    (ran : (Kill.execute raw).run ctx = .ok (out,after)) :
    ∃ n, out = .returns n ∧ KillR ctx.kernel group ⟨(raw.arg1.setWidth 32).toNat⟩ after.kernel ∧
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
    simp only [hg, Option.isSome_none, Bool.or_false, discard, action, allowed, queued, show Signal.SIGKILL ≠ Signal.SIGCONT by decide,
      show Signal.SIGKILL ≠ 0 by decide, beq_eq_false_iff_ne.mpr notSame, bind, StateT.bind,
      pure, StateT.pure, Except.pure, Except.bind, Bool.false_eq_true, ite_false] at ran
    cases woke : ctx.kernel.wakeForSignal group tid Signal.SIGKILL with
    | mk woken recipient =>
      have queue q := @KillR.queued ctx.kernel group tid q
      have commit q := @KillR.committed ctx.kernel group tid q fresh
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
          | exact queue _
          | exact commit _ ⟨_, rfl⟩)

/-- A recipient of `pid`'s signal is a live task of `pid`. -/
theorem wake_recipient {k : KernelData} {pid : ProcessId} {sugg x : Tid} {sig : Nat}
    (hit : (k.wakeForSignal pid sugg sig).2 = some x) :
    ∃ t, k.task? x = some t ∧ t.process = pid ∧ t.exitWork = none := by
  unfold KernelData.wakeForSignal at hit
  simp only [Id.run] at hit
  split at hit
  · split at hit
    · rename_i wants
      obtain rfl : sugg = x := by simpa [pure] using hit
      cases ht : k.task? sugg with
      | none => rw [ht] at wants; simp at wants
      | some t =>
        rw [ht] at wants
        simp only [Option.any_some, Bool.and_eq_true, beq_iff_eq, KernelData.wantsSignal,
          Option.isNone_iff_eq_none] at wants
        exact ⟨t, rfl, wants.1, wants.2.1.1⟩
    · split at hit
      · rename_i chosen task found
        obtain rfl : chosen = x := by simpa [pure] using hit
        have mem := threadsFrom_mem (List.mem_of_find?_eq_some found)
        have wants := List.find?_some found
        simp only [KernelData.wantsSignal, Bool.and_eq_true, Option.isNone_iff_eq_none] at wants
        exact ⟨task, mem.1, mem.2, wants.1.1⟩
      · simp [pure] at hit
  · simp [pure] at hit

/-- The queue and wake of a SIGKILL keep every process's exit fields and every task's group and exit
work. -/
theorem wake_queue_rk (tid : Tid) (k : KernelData) (pid : ProcessId) (sugg : Tid) (q : List Signal.Info) :
    ResumeKillStep tid k ((k.wakeForSignal pid sugg Signal.SIGKILL).1.modifyProcess pid
      fun p => {p with sharedPending := q}) := by
  obtain ⟨tasks, _, procs⟩ := wake_parts k pid sugg Signal.SIGKILL
  apply ResumeKillStep.of_views
  · intro p hit
    rw [SigStep.process?_modifyProcess'] at hit
    have pv := procs tid.toProcessId
    split at hit
    · rename_i same
      subst same
      obtain ⟨mid, was, rfl⟩ := Option.map_eq_some_iff.mp hit
      rw [was] at pv
      cases hk : k.process? tid.toProcessId with
      | none => rw [hk] at pv; cases pv
      | some old =>
        rw [hk] at pv
        have v : processSignalView mid = processSignalView old := Option.some.inj pv
        exact ⟨old, rfl, (congrArg (fun v => v.2.1) v).symm, (congrArg (fun v => v.2.2) v).symm⟩
    · rw [hit] at pv
      cases hk : k.process? tid.toProcessId with
      | none => rw [hk] at pv; cases pv
      | some old =>
        rw [hk] at pv
        have v : processSignalView p = processSignalView old := Option.some.inj pv
        exact ⟨old, rfl, (congrArg (fun v => v.2.1) v).symm, (congrArg (fun v => v.2.2) v).symm⟩
  · have eq := congrArg (Option.map (fun v => (v.1, v.2.1))) (tasks tid)
    have same : ((k.wakeForSignal pid sugg Signal.SIGKILL).1.modifyProcess pid
        fun p => {p with sharedPending := q}).task? tid = (k.wakeForSignal pid sugg Signal.SIGKILL).1.task? tid := rfl
    rw [same]
    simpa only [Option.map_map, Function.comp_def, rowNoWake] using eq

/-- PID 1's `kill` keeps the child's fields unless it is the `kill` of the live child, and emits
nothing. -/
theorem kill_rk {h s w answers r} {tid : Tid} (inv : Invariant installed h s w) (mi : MachineInv s)
    (facts : Procs.Facts s.external (some tid)) (big : 1 < tid.val)
    (p : KernelData.PendingSyscall s.external pid1) (number : (Engine.syscallNumber p.entry.context).toNat = 62)
    (ran : Syscalls.execute s.external 62 (Engine.syscallArguments p.entry.context) answers (Engine.cpuInfo P) = .ok r)
    (notLive : ¬ ((Engine.syscallArguments p.entry.context).arg1 = BitVec.ofNat 64 tid.val ∧
      aliveK tid s.external = true)) :
    ResumeKillStep tid s.external r.kernel ∧ NoExits r.events := by
  let args := Engine.syscallArguments p.entry.context
  obtain ⟨selected,present,phase⟩ := pendingSyscall_lookup p
  obtain ⟨active,sig⟩ := inv.endpoint.refined.kill.pending p.task p.entry present (.inl phase) number
  obtain ⟨_,_,child,_,_,_,_,lo,hi,idArg,groupAt,family,groupFound,_⟩ := active
  obtain rfl : tid = child := by
    have isIn : (s.external.process? child.toProcessId).isSome = true := by rw [groupFound]; rfl
    have mem : child.toProcessId ∈ s.external.processes := by
      change (s.external.processes.get? child.toProcessId).isSome = true at isIn
      simpa using isIn
    rcases facts.domain.group _ mem with init | same
    · have val := congrArg ProcessId.val init
      change child.val = 1 at val
      omega
    · have eq : child.toProcessId = tid.toProcessId := by simpa using same
      cases child; cases tid; exact (congrArg Tid.mk (congrArg ProcessId.val eq)).symm
  have decoded : (⟨(args.arg1.setWidth 32).toNat⟩ : Tid) = tid := by
    simpa only [args, idArg] using Contracts.Attempt.setWidth_tid hi
  have idNat : (args.arg1.setWidth 32).toNat = tid.val := congrArg Tid.val decoded
  have repr : 2 * (args.arg1.setWidth 32).toNat < 2^32 := by
    rw [idNat]
    change tid.val < 2^22 at hi
    omega
  have idInt := BitVec.toInt_eq_toNat_of_lt repr
  obtain ⟨parent,lookup,owner,_⟩ := inv.endpoint.pid1Process.task
  obtain rfl := Option.some.inj (lookup.symm.trans present)
  have separate : tid.toProcessId ≠ .namespaceInit := by
    intro eq; have same := congrArg ProcessId.val eq; change tid.val = 1 at same; omega
  obtain ⟨last, handler, events, tasks, _⟩ :=
    Cleanup.OpenEvents.dispatch_outcome_release (body := Kill.execute) rfl ran
  have procs : r.kernel.processes = last.kernel.processes :=
    (Walk.dispatch_rel (R := fun v => v.processes = last.kernel.processes) (post := fun _ => True)
      (handler := Kill.execute) rfl
      (fun {l o} body => by
        have same := handler.symm.trans body
        injection same with same
        injection same with h1 h2
        subst h2
        exact ⟨rfl, trivial⟩)
      (fun old quiet => quiet.processes.trans old) ran).1
  have tail : ResumeKillStep tid last.kernel r.kernel :=
    ResumeKillStep.tables tasks procs
  obtain ⟨_, _, effect, eventsSame⟩ := kill_effect_r args
    (ctx := ⟨s.external, answers, [], none, Engine.cpuInfo P⟩) selected present owner
    (group := tid.toProcessId) (by rw [decoded]; exact groupAt) groupFound separate
    (by change (args.arg2.setWidth 32).toNat = _; rw [sig]; rfl)
    (by rw [idInt,idNat]; omega) (by rw [idInt,idNat]; exact_mod_cast hi) handler
  have noEvents : NoExits r.events := by
    rw [events, eventsSame]; intro _ _ mem; cases mem
  refine ⟨?_, noEvents⟩
  rw [decoded] at effect
  generalize last.kernel = K at effect tail
  cases effect with
  | unchanged => exact tail
  | queued q => exact (wake_queue_rk tid _ _ _ q).trans tail
  | committed q fresh recipient =>
    exfalso
    apply notLive
    refine ⟨idArg, ?_⟩
    obtain ⟨x, hx⟩ := recipient
    obtain ⟨t, found, member, live⟩ := wake_recipient hx
    have lead := facts.leaders x t found
    obtain rfl : tid = x := by
      have eq : x.toProcessId = tid.toProcessId := lead.symm.trans member
      cases x; cases tid; exact (congrArg Tid.mk (congrArg ProcessId.val eq)).symm
    have leader := (Frame.Publication.Rows.initial mi).live tid t family found (member ▸ groupFound)
    unfold aliveK
    rw [found, groupFound]
    simp [live, fresh family groupFound, leader, Process.exitStatus]

end ProvableZdr.Gate.Proof.KfSigkill
