import ProvableZdr.Gate.Proof.Sub.KfSigkill.FatalGood
import ProvableZdr.Gate.Proof.Sub.KfSigkill.ReplyCurrentPid1

/-! # PID 1's `kill` (62) for `ConditionalStep`

PID 1's pending `kill` names an attempt's child with SIGKILL (`inv.endpoint.refined.kill.pending`);
in the domain {PID 1, `tid`} that child is `tid`. `kill_effect_g` is the parent's `kill_effect_r`
(a copy of its proof) recording the new shared queue: the group's old entries and one SIGKILL. A commit
stages SIGKILL on a group with a recipient, which is the child's own task, so its leader status is
unset (`Good.zombie`) and no published status changes. -/

namespace ProvableZdr.Gate.Proof.KfSigkill
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls LinuxUserProofs Contracts.Sink

/-- `KillR` with the new shared queue: old entries of `family` and SIGKILL. -/
inductive KillG (k : KernelData) (group : ProcessId) (tid : Tid) (family : Process) : KernelData → Prop where
  | unchanged : KillG k group tid family k
  | queued (q : List Signal.Info) (hq : ∀ i ∈ q, i ∈ family.sharedPending ∨ i.number = Signal.SIGKILL) :
      KillG k group tid family
        ((k.wakeForSignal group tid Signal.SIGKILL).1.modifyProcess group fun p => {p with sharedPending := q})
  | committed (q : List Signal.Info) (hq : ∀ i ∈ q, i ∈ family.sharedPending ∨ i.number = Signal.SIGKILL)
      (recipient : ∃ x, (k.wakeForSignal group tid Signal.SIGKILL).2 = some x) :
      KillG k group tid family
        (((k.wakeForSignal group tid Signal.SIGKILL).1.modifyProcess group fun p => {p with sharedPending := q}).modifyProcess
          group fun p => {p with groupExit := some (.killed Signal.SIGKILL false)})

macro "kill_q" : tactic => `(tactic| (
  intro i m
  simp only [List.mem_append, List.mem_singleton, List.mem_cons, List.not_mem_nil, or_false] at m
  first
    | exact .inl m
    | (rcases m with m | m
       · exact .inl (by first | exact m | exact List.mem_of_mem_erase m)
       · subst m; exact .inr rfl)))

/-- Copy of the parent's `kill_effect_r` (itself a copy of `kill_child_effect_q`), with `KillG`. -/
theorem kill_effect_g (raw : RawArguments) {ctx after : Context} {out : Outcome}
    {parent : Task} {group : ProcessId}
    (selected : ctx.kernel.current = some pid1) (present : ctx.kernel.task? pid1 = some parent)
    (owner : parent.process = .namespaceInit)
    (groupAt : ctx.kernel.signalGroup? ⟨(raw.arg1.setWidth 32).toNat⟩ = some group)
    {family : Process} (groupFound : ctx.kernel.process? group = some family)
    (separate : group ≠ .namespaceInit)
    (sig : (raw.arg2.setWidth 32).toNat = Signal.SIGKILL)
    (positive : 0 < (raw.arg1.setWidth 32).toInt) (bounded : (raw.arg1.setWidth 32).toInt < pidMaxLimit)
    (ran : (Kill.execute raw).run ctx = .ok (out,after)) :
    ∃ n, out = .returns n ∧ KillG ctx.kernel group ⟨(raw.arg1.setWidth 32).toNat⟩ family after.kernel ∧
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
    simp only [hg, Option.isSome_none, Bool.or_false, discard, action, allowed, queued, show Signal.SIGKILL ≠ Signal.SIGCONT by decide,
      show Signal.SIGKILL ≠ 0 by decide, beq_eq_false_iff_ne.mpr notSame, bind, StateT.bind,
      pure, StateT.pure, Except.pure, Except.bind, Bool.false_eq_true, ite_false] at ran
    cases woke : ctx.kernel.wakeForSignal group tid Signal.SIGKILL with
    | mk woken recipient =>
      have queue q hq := @KillG.queued ctx.kernel group tid family q hq
      have commit q hq := @KillG.committed ctx.kernel group tid family q hq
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
          | exact queue _ (by kill_q)
          | exact commit _ (by kill_q) ⟨_, rfl⟩)

/-- The wake and queue of a SIGKILL keep the child's statuses, and its group's queue gains only
SIGKILL. -/
theorem wake_queue_g {L : ExitConditions} {tid : Tid} (k : KernelData) (pid : ProcessId) (sugg : Tid)
    {family : Process} (found : k.process? pid = some family) (q : List Signal.Info)
    (hq : ∀ i ∈ q, i ∈ family.sharedPending ∨ i.number = Signal.SIGKILL) :
    ConditionalStep L tid k ((k.wakeForSignal pid sugg Signal.SIGKILL).1.modifyProcess pid
      fun p => {p with sharedPending := q}) := by
  obtain ⟨tasks, _, procs⟩ := wake_parts k pid sugg Signal.SIGKILL
  apply ConditionalStep.of_views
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
        have fo : old = family := Option.some.inj (hk.symm.trans found)
        subst fo
        have v : processSignalView mid = processSignalView old := Option.some.inj pv
        exact ⟨old, rfl, (congrArg (fun v => v.2.1) v).symm, (congrArg (fun v => v.2.2) v).symm, hq⟩
    · rw [hit] at pv
      cases hk : k.process? tid.toProcessId with
      | none => rw [hk] at pv; cases pv
      | some old =>
        rw [hk] at pv
        have v : processSignalView p = processSignalView old := Option.some.inj pv
        have sh : p.sharedPending = old.sharedPending := congrArg (fun v => v.1) v
        exact ⟨old, rfl, (congrArg (fun v => v.2.1) v).symm, (congrArg (fun v => v.2.2) v).symm,
          fun i m => .inl (sh ▸ m)⟩
  · intro t hit
    have same : ((k.wakeForSignal pid sugg Signal.SIGKILL).1.modifyProcess pid
        fun p => {p with sharedPending := q}).task? tid = (k.wakeForSignal pid sugg Signal.SIGKILL).1.task? tid := rfl
    rw [same] at hit
    have eq := tasks tid
    rw [hit] at eq
    cases hk : k.task? tid with
    | none => rw [hk] at eq; cases eq
    | some old =>
      rw [hk] at eq
      have v : rowNoWake t = rowNoWake old := Option.some.inj eq
      have work : t.exitWork = old.exitWork := congrArg (fun v => v.2.1) v
      have pend : t.pendingSignals = old.pendingSignals := congrArg (fun v => v.2.2.1) v
      exact ⟨old, rfl, work.symm, fun _ m => .inl (pend ▸ m)⟩

/-- A SIGKILL commit of a group whose leader status is unset keeps the child's fields. -/
theorem commit_g {L : ExitConditions} {tid : Tid} (k : KernelData) (pid : ProcessId)
    (quiet : ∀ p, k.process? pid = some p → pid = tid.toProcessId → p.leaderExitStatus = none) :
    ConditionalStep L tid k (k.modifyProcess pid fun p => {p with groupExit := some (.killed Signal.SIGKILL false)}) := by
  have look (x : ProcessId) (p : Process)
      (hit : (k.modifyProcess pid fun p => {p with groupExit := some (.killed Signal.SIGKILL false)}).process? x =
        some p) :
      (k.process? x = some p ∧ pid ≠ x) ∨
        ∃ old, k.process? x = some old ∧ pid = x ∧ p = {old with groupExit := some (.killed Signal.SIGKILL false)} := by
    rw [SigStep.process?_modifyProcess'] at hit
    split at hit
    · rename_i same
      subst same
      obtain ⟨old, was, rfl⟩ := Option.map_eq_some_iff.mp hit
      exact .inr ⟨old, was, rfl, rfl⟩
    · exact .inl ⟨hit, by assumption⟩
  have taskSame : (k.modifyProcess pid fun p => {p with groupExit := some (.killed Signal.SIGKILL false)}).task? =
      k.task? := rfl
  refine ⟨fun g => ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro p st hit ex
    rcases look _ p hit with ⟨was, _⟩ | ⟨old, was, _, rfl⟩
    · exact g.group p st was ex
    · cases ex; exact .inl rfl
  · intro p st hit ex
    rcases look _ p hit with ⟨was, _⟩ | ⟨old, was, _, rfl⟩
    · exact g.leader p st was ex
    · exact g.leader old st was ex
  · intro t w hit ex
    rw [taskSame] at hit
    exact g.work t w hit ex
  · intro t hit
    rw [taskSame] at hit
    exact g.pending t hit
  · intro p hit
    rcases look _ p hit with ⟨was, _⟩ | ⟨old, was, _, rfl⟩
    · exact g.shared p was
    · exact g.shared old was
  · intro p st hit ex
    rw [taskSame]
    rcases look _ p hit with ⟨was, _⟩ | ⟨old, was, _, rfl⟩
    · exact g.zombie p st was ex
    · exact g.zombie old st was ex
  · intro _ st pub present
    obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp present
    rcases look _ p hp with ⟨was, _⟩ | ⟨old, was, eq, rfl⟩
    · rw [was] at pub; rw [hp]; exact pub
    · have none_ := quiet old (eq ▸ was) eq
      rw [was] at pub
      simp [Process.exitStatus, none_] at pub
  · intro _ present
    obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp present
    rcases look _ p hp with ⟨was, _⟩ | ⟨old, was, _, _⟩ <;> simp [was]
  · intro _ ex t hit
    exact ex t hit
  · intro _ h
    rw [taskSame] at h
    exact h

/-- PID 1's `kill` keeps the child's status fields. -/
theorem kill_g {h s w answers r} {tid : Tid} {L : ExitConditions} (inv : Invariant installed h s w)
    (leaders : Procs.TaskLeaders s.external) (dom : ProcessDomain s.external (some tid))
    (p : KernelData.PendingSyscall s.external pid1) (number : (Engine.syscallNumber p.entry.context).toNat = 62)
    (ran : Syscalls.execute s.external 62 (Engine.syscallArguments p.entry.context) answers (Engine.cpuInfo P) = .ok r) :
    ConditionalStep L tid s.external r.kernel := by
  let args := Engine.syscallArguments p.entry.context
  obtain ⟨selected,present,phase⟩ := pendingSyscall_lookup p
  obtain ⟨active,sig⟩ := inv.endpoint.refined.kill.pending p.task p.entry present (.inl phase) number
  obtain ⟨_,_,child,_,_,_,_,lo,hi,idArg,groupAt,family,groupFound,_⟩ := active
  obtain rfl : tid = child := by
    have isIn : (s.external.process? child.toProcessId).isSome = true := by rw [groupFound]; rfl
    have mem : child.toProcessId ∈ s.external.processes := by
      change (s.external.processes.get? child.toProcessId).isSome = true at isIn
      simpa using isIn
    rcases dom.group _ mem with init | same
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
  have tail : ConditionalStep L tid last.kernel r.kernel := ConditionalStep.tables tasks procs
  obtain ⟨_, _, effect, _⟩ := kill_effect_g args
    (ctx := ⟨s.external, answers, [], none, Engine.cpuInfo P⟩) selected present owner
    (group := tid.toProcessId) (by rw [decoded]; exact groupAt) groupFound separate
    (by change (args.arg2.setWidth 32).toNat = _; rw [sig]; rfl)
    (by rw [idInt,idNat]; omega) (by rw [idInt,idNat]; exact_mod_cast hi) handler
  rw [decoded] at effect
  generalize last.kernel = K at effect tail
  cases effect with
  | unchanged => exact tail
  | queued q hq => exact (wake_queue_g _ _ _ groupFound q hq).trans tail
  | committed q hq recipient =>
    refine ConditionalStep.trans (ConditionalStep.cond fun g => ?_) tail
    refine (wake_queue_g _ _ _ groupFound q hq).trans (commit_g _ _ ?_)
    intro pr hit _
    obtain ⟨x, hx⟩ := recipient
    obtain ⟨t, found, member, _⟩ := wake_recipient hx
    have lead := leaders x t found
    obtain rfl : tid = x := by
      have eq : x.toProcessId = tid.toProcessId := lead.symm.trans member
      cases x; cases tid; exact (congrArg Tid.mk (congrArg ProcessId.val eq)).symm
    have famLeader : family.leaderExitStatus = none := by
      cases hl : family.leaderExitStatus with
      | none => rfl
      | some st =>
        have gone := g.zombie family st groupFound hl
        rw [found] at gone
        cases gone
    have pv := (wake_parts s.external tid.toProcessId tid Signal.SIGKILL).2.2 tid.toProcessId
    rw [SigStep.process?_modifyProcess', if_pos rfl] at hit
    obtain ⟨mid, wasMid, rfl⟩ := Option.map_eq_some_iff.mp hit
    rw [wasMid, groupFound] at pv
    have v : processSignalView mid = processSignalView family := Option.some.inj pv
    show mid.leaderExitStatus = none
    rw [show mid.leaderExitStatus = family.leaderExitStatus from congrArg (fun v => v.2.2) v]
    exact famLeader

end ProvableZdr.Gate.Proof.KfSigkill
