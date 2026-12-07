import ProvableZdr.Gate.Proof.Sub.KfSigkill.PubWalk
import ProvableZdr.Gate.Contracts.Sink.Kill

/-! # `Rows` through PID 1's `kill` of the child (62)

`kill_child_effect_pub` is `Contracts.Sink.kill_child_effect` (a copy of its proof, as the parent's
`kill_child_effect_q`) with the fact that matters here: `Kill.execute` changes a group only when it
has no published status and no committed exit (lean-x86 `Syscalls/Kill.lean:123`), so a committed
SIGKILL finds the group with no leader status, and the new `groupExit` publishes nothing. -/

namespace ProvableZdr.Gate.Proof.KfSigkill
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls LinuxUserProofs Contracts.Sink
open ProvableZdr.Gate.Proof.Frame.Publication

/-- The premises of `Rows.of_views`: each task keeps its group, each process both exit fields. -/
structure Views (k u : KernelData) : Prop where
  tasks : ∀ id, (u.task? id).map Task.process = (k.task? id).map Task.process
  groups : ∀ q p, u.process? q = some p → ∃ old, k.process? q = some old ∧
    old.groupExit = p.groupExit ∧ old.leaderExitStatus = p.leaderExitStatus

namespace Views

theorem refl (k : KernelData) : Views k k := ⟨fun _ => rfl, fun _ p hit => ⟨p, hit, rfl, rfl⟩⟩

theorem trans {a b c : KernelData} (ab : Views a b) (bc : Views b c) : Views a c := by
  refine ⟨fun id => (bc.tasks id).trans (ab.tasks id), fun q p hit => ?_⟩
  obtain ⟨mid, was, g1, l1⟩ := bc.groups q p hit
  obtain ⟨old, found, g2, l2⟩ := ab.groups q mid was
  exact ⟨old, found, g2.trans g1, l2.trans l1⟩

theorem rows {base k u : KernelData} (prior : Rows base k) (v : Views k u) : Rows base u :=
  prior.of_views v.tasks v.groups

theorem leader {k u : KernelData} (v : Views k u) {g : ProcessId}
    (live : ∀ p, k.process? g = some p → p.leaderExitStatus = none) :
    ∀ p, u.process? g = some p → p.leaderExitStatus = none := by
  intro p hit
  obtain ⟨old, was, _, same⟩ := v.groups g p hit
  exact same ▸ live old was

theorem modifyTask (k : KernelData) (tid : Tid) (f : Task → Task)
    (process : ∀ t, (f t).process = t.process) : Views k (k.modifyTask tid f) := by
  refine ⟨fun q => ?_, fun q p hit => ⟨p, hit, rfl, rfl⟩⟩
  rw [task?_modifyTask]
  split
  · subst q
    cases k.task? tid <;> simp [process]
  · rfl

theorem modifyProcess (k : KernelData) (pid : ProcessId) (f : Process → Process)
    (fields : ∀ p, (f p).groupExit = p.groupExit ∧ (f p).leaderExitStatus = p.leaderExitStatus) :
    Views k (k.modifyProcess pid f) := by
  refine ⟨fun _ => rfl, fun q p hit => ?_⟩
  rw [Procs.process?_modifyProcess] at hit
  split at hit
  · subst q
    obtain ⟨old, was, rfl⟩ := Option.map_eq_some_iff.mp hit
    exact ⟨old, was, (fields old).1.symm, (fields old).2.symm⟩
  · exact ⟨p, hit, rfl, rfl⟩

theorem wake {k w : KernelData} {pid tid sig recipient}
    (woke : k.wakeForSignal pid tid sig = (w,recipient)) : Views k w := by
  unfold KernelData.wakeForSignal at woke
  dsimp only [Id.run,pure,bind] at woke
  repeat' split at woke
  all_goals cases woke
  all_goals first
    | exact refl _
    | exact modifyTask _ _ _ (fun _ => rfl)
    | (refine (modifyProcess _ _ _ ?_).trans (modifyTask _ _ _ ?_) <;> intro <;> first | exact ⟨rfl, rfl⟩ | rfl)

end Views

/-- Committing a group exit to a group with no leader status publishes nothing. -/
theorem commit_pub {base k : KernelData} (m : Rows base k) (pid : ProcessId)
    (live : ∀ p, k.process? pid = some p → p.leaderExitStatus = none) (st : ExitStatus) :
    Rows base (k.modifyProcess pid (fun p => {p with groupExit := some st})) := by
  constructor
  · intro q s' pub
    obtain ⟨p, found, status⟩ := Option.bind_eq_some_iff.mp pub
    rw [Procs.process?_modifyProcess] at found
    split at found
    · subst q
      obtain ⟨old, was, rfl⟩ := Option.map_eq_some_iff.mp found
      simp [Process.exitStatus, live old was] at status
    · exact m.retained q s' (Option.bind_eq_some_iff.mpr ⟨p, found, status⟩)
  · intro tid t p hit group
    have hit' : k.task? tid = some t := hit
    rw [Procs.process?_modifyProcess] at group
    split at group
    · rename_i same
      obtain ⟨old, was, rfl⟩ := Option.map_eq_some_iff.mp group
      exact m.live tid t old hit' (by rw [← same]; exact was)
    · exact m.live tid t p hit' group

/-- `Contracts.Sink.ChildKillEffect` with the group's missing leader status at a change. -/
inductive KillPub (k : KernelData) (group : ProcessId) (tid : Tid) : KernelData → Prop where
  | unchanged : KillPub k group tid k
  | queued (q : List Signal.Info) :
      KillPub k group tid
        ((k.wakeForSignal group tid Signal.SIGKILL).1.modifyProcess group fun p => {p with sharedPending := q})
  | committed (q : List Signal.Info)
      (live : ∀ p, k.process? group = some p → p.leaderExitStatus = none) :
      KillPub k group tid
        (((k.wakeForSignal group tid Signal.SIGKILL).1.modifyProcess group fun p => {p with sharedPending := q}).modifyProcess
          group fun p => {p with groupExit := some (.killed Signal.SIGKILL false)})

theorem KillPub.rows {base k u : KernelData} {group tid} (m : Rows base k) (effect : KillPub k group tid u) :
    Rows base u := by
  cases effect with
  | unchanged => exact m
  | queued q =>
    exact ((Views.wake (k := k) (pid := group) (tid := tid) (sig := Signal.SIGKILL) (Prod.eta _).symm).trans (Views.modifyProcess _ group
      (fun p => {p with sharedPending := q}) (fun _ => ⟨rfl, rfl⟩))).rows m
  | committed q live =>
    have v := (Views.wake (k := k) (pid := group) (tid := tid) (sig := Signal.SIGKILL) (Prod.eta _).symm).trans (Views.modifyProcess _ group
      (fun p => {p with sharedPending := q}) (fun _ => ⟨rfl, rfl⟩))
    exact commit_pub (v.rows m) group (v.leader live) _

set_option quotPrecheck false

theorem kill_child_effect_pub (raw : RawArguments) {ctx after : Context} {out : Outcome}
    {parent : Task} {group : ProcessId}
    (selected : ctx.kernel.current = some pid1) (present : ctx.kernel.task? pid1 = some parent)
    (owner : parent.process = .namespaceInit)
    (groupAt : ctx.kernel.signalGroup? ⟨(raw.arg1.setWidth 32).toNat⟩ = some group)
    {family : Process} (groupFound : ctx.kernel.process? group = some family)
    (separate : group ≠ .namespaceInit)
    (sig : (raw.arg2.setWidth 32).toNat = Signal.SIGKILL)
    (positive : 0 < (raw.arg1.setWidth 32).toInt) (bounded : (raw.arg1.setWidth 32).toInt < pidMaxLimit)
    (ran : (Kill.execute raw).run ctx = .ok (out,after)) :
    ∃ n, out = .returns n ∧ KillPub ctx.kernel group ⟨(raw.arg1.setWidth 32).toNat⟩ after.kernel := by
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
    cases hs : family.exitStatus with
    | some st =>
      simp only [hs, Option.isSome_some, Bool.or_true, Bool.true_or, ite_true, discard, action, allowed, queued,
        show Signal.SIGKILL ≠ Signal.SIGCONT by decide, show Signal.SIGKILL ≠ 0 by decide,
        beq_eq_false_iff_ne.mpr notSame, bind, StateT.bind, pure, StateT.pure, Except.pure, Except.bind,
        Bool.false_eq_true, ite_false] at ran
      repeat' split at ran
      all_goals first | contradiction | (cases ran; exact ⟨_, rfl, .unchanged⟩)
    | none =>
    have live : ∀ p, ctx.kernel.process? group = some p → p.leaderExitStatus = none := by
      intro p hp
      rw [groupFound] at hp
      cases hp
      exact Option.map_eq_none_iff.mp hs
    cases hg : family.groupExit with
    | some st =>
      simp only [hg, hs, Option.isSome_some, Option.isSome_none, Bool.or_true, ite_true, discard, action,
        allowed, queued, show Signal.SIGKILL ≠ Signal.SIGCONT by decide, show Signal.SIGKILL ≠ 0 by decide,
        beq_eq_false_iff_ne.mpr notSame, bind, StateT.bind, pure, StateT.pure, Except.pure, Except.bind,
        Bool.false_eq_true, ite_false] at ran
      repeat' split at ran
      all_goals first | contradiction | (cases ran; exact ⟨_, rfl, .unchanged⟩)
    | none =>
    simp only [hg, hs, Option.isSome_none, Bool.or_false, discard, action, allowed, queued,
      show Signal.SIGKILL ≠ Signal.SIGCONT by decide,
      show Signal.SIGKILL ≠ 0 by decide, beq_eq_false_iff_ne.mpr notSame, bind, StateT.bind,
      pure, StateT.pure, Except.pure, Except.bind, Bool.false_eq_true, ite_false] at ran
    cases woke : ctx.kernel.wakeForSignal group tid Signal.SIGKILL with
    | mk woken recipient =>
      have queue q := @KillPub.queued ctx.kernel group tid q
      have commit q := @KillPub.committed ctx.kernel group tid q live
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
          | exact .unchanged
          | exact queue _
          | exact commit _)

/-- PID 1's `kill` keeps the rows. Site facts from the main proof at the source, as in
`MaskSteps.kill_rows`. -/
theorem kill_pub {h s w answers r} {base : KernelData} (inv : Invariant installed h s w)
    (m : Rows base s.external)
    (p : KernelData.PendingSyscall s.external pid1) (number : (Engine.syscallNumber p.entry.context).toNat = 62)
    (ran : Syscalls.execute s.external 62 (Engine.syscallArguments p.entry.context) answers (Engine.cpuInfo P) = .ok r) :
    Rows base r.kernel := by
  let args := Engine.syscallArguments p.entry.context
  obtain ⟨selected,present,phase⟩ := pendingSyscall_lookup p
  obtain ⟨active,sig⟩ := inv.endpoint.refined.kill.pending p.task p.entry present (.inl phase) number
  obtain ⟨_,_,tid,_,_,_,_,lo,hi,idArg,groupAt,family,groupFound,_⟩ := active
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
  apply Pub.dispatch m (handler := Kill.execute) rfl _ ran
  intro last out body
  obtain ⟨_, _, changed⟩ := kill_child_effect_pub args
    (ctx := {kernel := s.external,answers,cpu := Engine.cpuInfo P}) selected present owner
    (group := tid.toProcessId) (by simpa only [decoded] using groupAt) groupFound
    (by intro eq; have same := congrArg ProcessId.val eq; change tid.val = 1 at same; omega)
    (by change ((Engine.syscallArguments p.entry.context).arg2.setWidth 32).toNat = _; rw [sig]; rfl)
    (by rw [idInt,idNat]; omega) (by rw [idInt,idNat]; exact_mod_cast hi) body
  exact changed.rows m

end ProvableZdr.Gate.Proof.KfSigkill
