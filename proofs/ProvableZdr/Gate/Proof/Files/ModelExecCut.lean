import ProvableZdr.Gate.Proof.Launch.AttemptStepHistory
import ProvableZdr.Gate.Proof.Faithful.ForkProvenance
import ProvableZdr.Gate.Contracts.Reply.ObserveShape
import ProvableZdr.Gate.Contracts.Reply.NsmEdge
import ProvableZdr.Gate.Contracts.Reply.SessionStage
import ProvableZdr.Gate.Contracts.Reply.Complete
import ProvableZdr.Gate.Contracts.Launch.ExecHistory

/-! # The session is serving at the selected exec

At the exec edge of an attempt that later emits its reply, the session is in a serving
phase, and the exec edge leaves the session alone.

* The child is a live task before the exec, so it is the outstanding child, and the
  monitor's active attempt has it as child with no wait recorded
  (`outstandingChild_eq_active`).
* That attempt has emitted nothing yet (`MInv.good`). A terminal phase keeps every emitted
  reply (`observe_kept`), so the phase is not terminal, and the phase invariant leaves the
  serving phases only.
* An edge without a PID 1 call feeds the session nothing (`observe_other`). -/

namespace ProvableZdr.Gate.Proof.Files
open Spec Spec.Gate LinuxUser LinuxUserPrelude
open ProvableZdr.Gate.Contracts.Attempt (feed_def fileStep_def requestStep_def modifyAttempt_def
  modifyAttempt_session modifyAttempt_get inv_forIn inv_bind_forIn PhaseOk Full Post)
open ProvableZdr.Gate.Contracts.Reply (Cls cls feed_eff acceptBytes_keep gen_bind_forIn
  gen_bind_forIn_mem gen_have_jp1 nsm_reply_facts)
open ProvableZdr.Gate.Proof.Launch (isTerminalPhase isTerminalPhase_step activeChild
  outstandingChild_eq_active attempt_birth_and_active minv_monAt send82Quiet_of_invariant)

set_option quotPrecheck false
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false
local notation "ModifyAttempt" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.modifyAttempt
local notation "Feed" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.feed
local notation "RequestStep" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.requestStep
local notation "FileStep" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.fileStep

/-! ## A terminal phase keeps the emitted replies -/

/-- From a terminal phase, the phase stays terminal and every attempt keeps its emitted
reply. -/
def TermKept (a x : Monitor) : Prop :=
  isTerminalPhase a.session.phase = false ∨
    (isTerminalPhase x.session.phase = true ∧
      ∀ (j : Nat) (q' : Attempt), x.attempts[j]? = some q' →
        ∃ q : Attempt, a.attempts[j]? = some q ∧ q'.emittedReply = q.emittedReply)

theorem TermKept.of {a x : Monitor}
    (h : isTerminalPhase a.session.phase = true →
      isTerminalPhase x.session.phase = true ∧
        ∀ (j : Nat) (q' : Attempt), x.attempts[j]? = some q' →
          ∃ q : Attempt, a.attempts[j]? = some q ∧ q'.emittedReply = q.emittedReply) : TermKept a x := by
  cases t : isTerminalPhase a.session.phase with
  | false => exact .inl t
  | true => exact .inr (h t)

theorem TermKept.keep {a x : Monitor} (k : TermKept a x) (t : isTerminalPhase a.session.phase = true) :
    isTerminalPhase x.session.phase = true ∧
      ∀ (j : Nat) (q' : Attempt), x.attempts[j]? = some q' →
        ∃ q : Attempt, a.attempts[j]? = some q ∧ q'.emittedReply = q.emittedReply := by
  rcases k with f | k
  · rw [t] at f; cases f
  · exact k

theorem TermKept.refl (a : Monitor) : TermKept a a := TermKept.of fun t => ⟨t, fun _ q' h => ⟨q', h, rfl⟩⟩

theorem TermKept.trans {a b x : Monitor} (r : TermKept a b) (s : TermKept b x) : TermKept a x := by
  refine TermKept.of fun t => ?_
  obtain ⟨tb, kb⟩ := r.keep t
  obtain ⟨tx, kx⟩ := s.keep tb
  refine ⟨tx, fun j q'' h => ?_⟩
  obtain ⟨q', hb, e1⟩ := kx j q'' h
  obtain ⟨q, ha, e2⟩ := kb j q' hb
  exact ⟨q, ha, e1.trans e2⟩

theorem kept_fields {a x : Monitor} (att : x.attempts = a.attempts) (ses : x.session = a.session) :
    TermKept a x :=
  TermKept.of fun t => ⟨by rw [ses]; exact t, fun j q' h => ⟨q', by rw [← att]; exact h, rfl⟩⟩

theorem kept_modify {a : Monitor} {f : Attempt → Attempt}
    (hf : ∀ q, (f q).emittedReply = q.emittedReply) : TermKept a (ModifyAttempt a f) := by
  refine TermKept.of fun t => ⟨by rw [modifyAttempt_session]; exact t, fun j q' h => ?_⟩
  rw [modifyAttempt_get] at h
  split at h
  · obtain ⟨old, found, rfl⟩ := Option.map_eq_some_iff.mp h
    exact ⟨old, found, hf old⟩
  · exact ⟨q', h, rfl⟩

theorem kept_feed (a : Monitor) (input : Input) : TermKept a (Feed a input) := by
  refine TermKept.of fun t => ?_
  have t' := isTerminalPhase_step input t
  have same : (Feed a input).attempts = a.attempts := by
    rw [feed_def]
    dsimp only [Id.run]
    generalize step a.session input = s at t'
    repeat' split
    all_goals simp_all [isTerminalPhase, pure]
  exact ⟨by rw [(feed_eff a input).1]; exact t', fun j q' h => ⟨q', by rw [← same]; exact h, rfl⟩⟩

theorem kept_accept (a : Monitor) (bs : ByteArray) : TermKept a (acceptBytes a bs) := by
  refine TermKept.of fun t => ?_
  have same : (acceptBytes a bs).attempts = a.attempts := by
    unfold acceptBytes
    dsimp only [Id.run]
    repeat' split
    all_goals simp_all [isTerminalPhase, pure]
  exact ⟨by rw [(acceptBytes_keep a bs).1]; exact t,
    fun j q' h => ⟨q', by rw [← same]; exact h, rfl⟩⟩

theorem kept_modify_fields {a x : Monitor} {f : Attempt → Attempt}
    (att : x.attempts = (ModifyAttempt a f).attempts)
    (ses : x.session = (ModifyAttempt a f).session)
    (hf : ∀ q, (f q).emittedReply = q.emittedReply) : TermKept a x :=
  (kept_modify hf).trans (kept_fields att ses)

/-- One handler result: the monitor, a record update of it, an update of the active
attempt that keeps the emitted reply, and a feed after any of these. -/
local macro "kept_one" : tactic => `(tactic| first
  | exact TermKept.refl _
  | (refine kept_fields ?att ?ses
     case att => rfl
     case ses => rfl)
  | exact kept_feed _ _
  | (refine TermKept.trans (kept_fields ?att ?ses) (kept_feed _ _)
     case att => rfl
     case ses => rfl)
  | (refine kept_modify ?hf
     case hf => intro _; rfl)
  | (refine TermKept.trans (kept_modify ?hf) (kept_feed _ _)
     case hf => intro _; rfl)
  | (refine TermKept.trans ?first (kept_feed _ _)
     exact kept_modify_fields rfl rfl (by intro _; rfl)))

theorem kept_requestStep (a : Monitor) (q : Attempt) (e : Edge) (c : Call) (n : Int) :
    TermKept a (RequestStep a q e c n) := by
  rw [requestStep_def]
  generalize requestDeadlines = rd
  dsimp only [Id.run]
  repeat' split
  all_goals (try simp only [pure])
  all_goals first
    | kept_one
    | skip
  all_goals fail "leaf"

theorem kept_fileStep (a : Monitor) (e : Edge) (c : Call) (n : Int) : TermKept a (FileStep a e c n) := by
  rw [fileStep_def]
  simp only [Id.run]
  repeat' split
  all_goals (try simp only [pure])
  all_goals first
    | kept_one
    | skip
  all_goals fail "leaf"

local macro "kept_leaf" : tactic => `(tactic| first
  | assumption
  | (refine TermKept.trans ?_ (kept_fields rfl rfl); assumption)
  | (refine TermKept.trans ?_ (kept_feed _ _); assumption)
  | (refine TermKept.trans ?_ ((kept_fields rfl rfl).trans (kept_feed _ _)); assumption)
  | (refine TermKept.trans ?_ (kept_accept _ _); assumption)
  | (refine TermKept.trans ?_ (kept_fileStep _ _ _ _); assumption)
  | (refine TermKept.trans ?_ (kept_requestStep _ _ _ _ _); assumption)
  | (refine TermKept.trans ?_ ((kept_feed _ _).trans ((kept_fields rfl rfl).trans (kept_feed _ _))); assumption)
  | (refine TermKept.trans ?_ ((kept_fields rfl rfl).trans ((kept_fields rfl rfl).trans (kept_feed _ _))); assumption))

set_option maxHeartbeats 4000000 in
/-- One monitor edge from a terminal phase keeps every emitted reply. -/
theorem observe_kept (m : Model) (a : Monitor) (e : Edge) : TermKept a (observe m a e) := by
  unfold ProvableZdr.Spec.Gate.observe
  unfold Id.run
  repeat inv_have_step
  refine inv_bind_forIn _ _ _ _ (TermKept.refl a) ?_ ?_
  · intro op b hb
    try simp only []
    repeat' split
    all_goals kept_leaf
  · intro b hb
    inv_have_step
    split
    inv_have_step
    · intro r b hb
      refine inv_bind_forIn _ _ _ _ hb ?_ ?_
      · intro raw b' hb'
        exact hb'.trans (kept_feed b' (.nsm raw))
      · intro b hb
        repeat' (first
          | inv_have_step
          | inv_ite_step
          | inv_pure_step
          | (intro)
          | (split))
        all_goals first
          | kept_leaf
          | (refine TermKept.trans hb (TermKept.trans (kept_feed b .fatal)
              (TermKept.trans (kept_fields ?att ?ses) (kept_feed _ _)))
             case att => rfl
             case ses => rfl)
          | (apply_assumption; done)
          | skip
        all_goals fail "leaf"
    · intro J hJ
      split
      · repeat inv_have_step
        exact hJ _ _ (hb.trans (kept_fields rfl rfl))
      · exact hJ _ _ hb

theorem kept_fold (m : Model) (rest : List Edge) (a : Monitor) :
    TermKept a (rest.foldl (fun a e => {(observe m a e) with pos := a.pos + 1}) a) := by
  induction rest generalizing a with
  | nil => exact TermKept.refl a
  | cons e rest ih =>
    rw [List.foldl_cons]
    exact TermKept.trans (TermKept.trans (observe_kept m a e)
      (kept_fields (x := {(observe m a e) with pos := a.pos + 1}) rfl rfl)) (ih _)

/-- Once a prefix ends in a terminal phase, every later attempt record has the emitted
reply it had at that prefix. -/
theorem kept_history (pre rest : List Edge) :
    TermKept (monAt installed pre) (monAt installed (pre ++ rest)) := by
  have split : monAt installed (pre ++ rest) =
      rest.foldl (fun a e => {(observe installed a e) with pos := a.pos + 1}) (monAt installed pre) := by
    simp [monAt, monitor, List.foldl_append]
  rw [split]
  exact kept_fold installed rest _

/-! ## An edge without a PID 1 call leaves the session alone -/

/-- The session is the one before the edge. -/
structure Quiet (a x : Monitor) : Prop where
  session : x.session = a.session

/-- An edge without a PID 1 call has no NSM reply. -/
theorem nsm_quiet_other {e : Edge} (other : ∀ c, e.call = some c → c.tid ≠ pid1) :
    (installed.nsm.observe e).2 = [] := by
  cases hr : (installed.nsm.observe e).2 with
  | nil => rfl
  | cons r rs =>
    obtain ⟨_, _, _, _, c', _, _, hc', p1, _⟩ := nsm_reply_facts (e := e) (by rw [hr]; simp)
    exact absurd p1 (other c' hc')

theorem pid_absurd {e : Edge} {c : Call} (other : ∀ c, e.call = some c → c.tid ≠ pid1)
    (call : e.call = some c) (pid : ¬(c.tid != pid1) = true) : False :=
  other c call (by simpa using pid)

set_option maxHeartbeats 4000000 in
theorem observe_other (a : Monitor) (e : Edge) (other : ∀ c, e.call = some c → c.tid ≠ pid1) :
    Quiet a (observe installed a e) := by
  have none_ := nsm_quiet_other other
  unfold ProvableZdr.Spec.Gate.observe
  unfold Id.run
  repeat inv_have_step
  refine gen_bind_forIn (Q := Quiet a) _ _ _ _ ⟨rfl⟩ ?_ ?_
  · intro op b hb
    try simp only []
    repeat' split
    all_goals first
      | exact hb
      | exact ⟨hb.session⟩
      | exact ⟨(acceptBytes_keep b _).1.trans hb.session⟩
  · intro b hb
    inv_have_step
    split
    gen_jp_step (Quiet a)
    · intro r b hb
      refine gen_bind_forIn_mem (Q := Quiet a) _ _ _ _ hb ?_ ?_
      · intro raw mem b' hb'
        exfalso
        have m2 : raw ∈ (installed.nsm.observe e).2 := by
          rw [‹installed.nsm.observe e = _›]; exact mem
        rw [none_] at m2
        cases m2
      · intro b hb
        repeat' (first
          | gen_jp_step (fun x => x = b)
          | inv_have_step
          | inv_ite_step
          | inv_pure_step
          | (intro _ b' hb'; subst b')
          | (intro)
          | (split))
        all_goals first
          | (exfalso; exact pid_absurd other (by assumption) (by assumption))
          | exact hb
          | exact ⟨hb.session⟩
          | (apply_assumption <;> rfl)
          | (apply_assumption; done)
          | skip
        all_goals fail "leaf"
    · intro J hJ
      split
      · repeat inv_have_step
        exact hJ _ _ ⟨hb.session⟩
      · exact hJ _ _ hb

/-! ## The exec edge -/

/-- The task that executes is the current task and is present before the edge. -/
theorem executed_before {e : Edge} {tid : Tid} (hit : executed e tid = true) :
    (∃ answers, e.decision = .reply answers) ∧ e.before.external.current = some tid ∧
      (e.before.external.task? tid).isSome = true := by
  obtain ⟨before, decision, after, events⟩ := e
  cases decision with
  | reply answers =>
    refine ⟨⟨answers, rfl⟩, ?_⟩
    by_cases cur : before.external.current = some tid
    · refine ⟨cur, ?_⟩
      cases tk : before.external.task? tid with
      | some t => rfl
      | none => simp [executed, Id.run, cur, tk] at hit
    · simp [executed, Id.run, cur] at hit
  | _ => simp [executed, Id.run] at hit

/-- The call observed on a reply edge is the current task's. -/
theorem reply_call_tid {e : Edge} {answers : List Syscalls.Answer} {tid : Tid}
    (dec : e.decision = .reply answers) (cur : e.before.external.current = some tid) {c : Call}
    (call : e.call = some c) : c.tid = tid := by
  obtain ⟨s, d, u, es⟩ := e
  change d = _ at dec
  subst dec
  change s.external.current = some tid at cur
  cases p : s.external.pendingSyscall? tid with
  | none => simp [Edge.call, cur, p] at call
  | some caller =>
    simp [Edge.call, cur, p] at call
    rw [← call]

/-- The exec edge of a child has no PID 1 call. -/
theorem exec_not_pid1 {e : Edge} {tid : Tid} (hit : executed e tid = true) (other : tid ≠ pid1) :
    ∀ c, e.call = some c → c.tid ≠ pid1 := by
  obtain ⟨⟨answers, dec⟩, cur, _⟩ := executed_before hit
  intro c call
  rw [reply_call_tid dec cur call]
  exact other

/-- The exec selected by the projection is inside the attempt's window. -/
theorem exec_inside {tr : Trace} {q : Attempt} {run : ChildRun} {joint : KernelState}
    (projected : childProjection tr q = some run) (start : run.jointStart = some joint) :
    projectionExecIndex tr q run.tid ≤ q.finishAt.getD tr.edges.length := by
  unfold childProjection at projected
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at projected
  obtain ⟨tid, _, source, _, sink, _, projected⟩ := projected
  let es := attemptEdges tr q
  let cut := (deadlinePrefix tid es).getD es
  split at projected
  · simp only [Option.bind_eq_some_iff, Option.some.injEq] at projected
    obtain ⟨_, _, rfl⟩ := projected
    cases start
  next exec tail eq =>
    have eq : cut.dropWhile (fun e => !executed e tid) = exec :: tail := eq
    cases projected
    let before := cut.takeWhile (fun e => !executed e tid)
    have split : before ++ exec :: tail = cut := by
      simpa only [before, ← eq] using
        (List.takeWhile_append_dropWhile (l := cut) (p := fun e => !executed e tid))
    have inCut : cut[before.length]? = some exec := by
      rw [← split, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
      rfl
    have inAttempt : es[before.length]? = some exec := by
      cases bounded : deadlinePrefix tid es with
      | none => simpa only [cut, bounded, Option.getD_none] using inCut
      | some p =>
        have found : p[before.length]? = some exec := by
          simpa only [cut, bounded, Option.getD_some] using inCut
        rw [(deadlinePrefix_cut bounded).1, List.getElem?_take] at found
        split at found <;> first | exact found | contradiction
    change ((tr.edges.take _).drop (q.beginAt + 1))[before.length]? = some exec at inAttempt
    rw [List.getElem?_drop, List.getElem?_take] at inAttempt
    split at inAttempt
    · rename_i lt
      show q.beginAt + 1 + before.length ≤ q.finishAt.getD tr.edges.length
      omega
    · contradiction

/-- A recorded child is not PID 1: its tid is a positive fork result of PID 1. -/
theorem child_not_pid1 {tr : Trace} {last : KernelState} {cursor : Cursor} {i : Nat} {q : Attempt}
    {tid : Tid} (inv : Invariant installed tr.edges last cursor)
    (rmi : ∀ {h : List Edge} {s : KernelState}, Reached installed h s → MachineInv s)
    (index : (monitor installed tr).attempts[i]? = some q) (child : q.child = some tid) :
    tid ≠ pid1 := by
  obtain ⟨rec, _⟩ := Contracts.Attempt.recAt_monitor installed tr
  obtain ⟨F, x, c, n, _, _, at_, call, who, nr, res, name⟩ := (rec.wit i q index).child tid child
  intro eq
  by_cases pos : 0 < n
  · have ret : c.result = some (Int.ofNat tid.val) := by
      rw [res, name]
      simp [Int.toNat_of_nonneg (Int.le_of_lt pos)]
    obtain ⟨_, source⟩ := inv.prefix F x at_
    have live := (Frame.observed_fork_live source (rmi source.reached)
      (reached_edge_step inv.reached (List.mem_of_getElem? at_)) call who nr ret).1
    rw [eq] at live
    exact absurd live (by decide)
  · have zero : n.toNat = 0 := Int.toNat_eq_zero.mpr (Int.not_lt.mp pos)
    rw [name, zero] at eq
    exact absurd (congrArg Tid.val eq) (by decide)

/-- After the selected exec of an attempt that later emits its reply, the session is
serving a request. -/
theorem exec_serving {tr : Trace} {last : KernelState} {cursor : Cursor} {i : Nat}
    {q : Attempt} {tid : Tid} {exec : Edge}
    (inv : Invariant installed tr.edges last cursor)
    (index : (monitor installed tr).attempts[i]? = some q)
    (emitted : q.emittedReply.isSome = true)
    (found : tr.edges[projectionExecIndex tr q tid]? = some exec)
    (hit : executed exec tid = true)
    (inside : projectionExecIndex tr q tid ≤ q.finishAt.getD tr.edges.length)
    (other : tid ≠ pid1) :
    ∃ keys n, cls (monAt installed
      (tr.edges.take (projectionExecIndex tr q tid) ++ [exec])).session.phase = .serving keys n := by
  have lo : q.beginAt + 1 ≤ projectionExecIndex tr q tid := by
    dsimp only [projectionExecIndex]; omega
  generalize projectionExecIndex tr q tid = k at found inside lo ⊢
  have klt : k < tr.edges.length := (List.getElem?_eq_some_iff.mp found).1
  have valid : (monAt installed tr.edges).valid = true := inv.endpoint.monitor
  have index' : (monAt installed tr.edges).attempts[i]? = some q := index
  have quiet := send82Quiet_of_invariant inv
  obtain ⟨_, _, _, act⟩ := attempt_birth_and_active installed tr.edges valid
    (fun j lt => quiet j (Nat.le_of_lt lt)) index'
  obtain ⟨active, qk, at_k, _⟩ := act k lo (Nat.le_of_lt klt)
    (fun f fin => by rw [fin] at inside; exact inside)
  -- the child is live before the exec, so it is the outstanding child
  obtain ⟨_, src⟩ := inv.prefix k exec found
  obtain ⟨_, _, task⟩ := executed_before hit
  have member : tid ∈ exec.before.external.tasks := Std.TreeMap.mem_iff_isSome_getElem?.mpr task
  have out : outstandingChild (tr.edges.take k) = some tid := by
    rcases src.endpoint.refined.lifetime.domain.task tid member with p | c
    · exact absurd p other
    · exact c.symm
  have validK : (monAt installed (tr.edges.take k)).valid = true := by
    have cut := Contracts.Reply.valid_prefix (m := installed) (pre := tr.edges.take k)
      (suffix := tr.edges.drop k)
    rw [List.take_append_drop] at cut
    exact cut valid
  have ac := outstandingChild_eq_active installed (tr.edges.take k) validK
  rw [out] at ac
  have fields : qk.waited = none ∧ qk.child = some tid := by
    unfold activeChild at ac
    rw [active] at ac
    simp only [Option.bind_some] at ac
    rw [at_k] at ac
    simp only [Option.bind_some] at ac
    cases wk : qk.waited with
    | some st => rw [wk] at ac; simp at ac
    | none => rw [wk] at ac; exact ⟨rfl, by simpa using ac.symm⟩
  -- it has emitted nothing yet
  have mi := minv_monAt installed (tr.edges.take k)
  have noReply : qk.emittedReply = none := by
    cases er : qk.emittedReply with
    | none => rfl
    | some r =>
      have post : Contracts.Attempt.Post qk := (mi.good i qk at_k).1 (by rw [er]; rfl) (by rw [fields.2]; rfl)
      have w := post.1.2.2.2.1
      rw [fields.1] at w
      cases w
  obtain ⟨q', at', ok⟩ := mi.active i active
  rw [at_k] at at'
  cases at'
  -- so the phase is not terminal
  have notTerm : isTerminalPhase (monAt installed (tr.edges.take k)).session.phase = false := by
    cases t : isTerminalPhase (monAt installed (tr.edges.take k)).session.phase with
    | false => rfl
    | true =>
      have kept := (kept_history (tr.edges.take k) (tr.edges.drop k)).keep t
      rw [List.take_append_drop] at kept
      obtain ⟨q0, at0, same⟩ := kept.2 i q index'
      rw [at_k] at at0
      cases at0
      rw [same, noReply] at emitted
      cases emitted
  have serving : ∃ keys n,
      cls (monAt installed (tr.edges.take k)).session.phase = .serving keys n := by
    generalize (monAt installed (tr.edges.take k)).session.phase = ph at ok notTerm
    cases ph with
    | starting keys n => exact ⟨keys, n, rfl⟩
    | forking keys n _ _ => exact ⟨keys, n, rfl⟩
    | waitingToKill keys n _ _ => exact ⟨keys, n, rfl⟩
    | collecting keys n _ => exact ⟨keys, n, rfl⟩
    | waitingToReply keys n _ _ => exact ⟨keys, n, rfl⟩
    | sending f next =>
      have post : Contracts.Attempt.Post qk := ok.2.2.1 (by rw [fields.2]; rfl)
      have w := post.1.2.2.2.1
      rw [fields.1] at w
      cases w
    | truncating => cases notTerm
    | retryTruncate => cases notTerm
    | paused => cases notTerm
    | _ => exact ok.elim
  -- and the exec edge feeds the session nothing
  obtain ⟨keys, n, ph⟩ := serving
  refine ⟨keys, n, ?_⟩
  have snoc : (monAt installed (tr.edges.take k ++ [exec])).session =
      (observe installed (monAt installed (tr.edges.take k)) exec).session := by
    simp [monAt, monitor, List.foldl_append]
  rw [snoc, (observe_other _ _ (exec_not_pid1 hit other)).session]
  exact ph

end ProvableZdr.Gate.Proof.Files
