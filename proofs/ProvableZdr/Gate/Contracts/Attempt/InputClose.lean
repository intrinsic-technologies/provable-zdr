import ProvableZdr.Gate.Contracts.Attempt.History

/-! Where the request monitor's `inputClosed` record comes from.

`Closed edges pos q` says that `q.inputClosed` was written while observing an edge of `edges` at
or before position `pos`, after which the attempt's input pipe has no writer, and that this edge
is not after the PID-1 fork that set `q.child`. It holds of every attempt of every monitor state
on a trace, with no validity assumption (`closeAt_monitor`): the observer sets `inputClosed` only
after reading the writer test in the edge's target state, only before the start time is recorded,
and it records a child only after the start time.

The traversal is the one of `Attempt/History.lean`, for this predicate. -/
namespace ProvableZdr.Gate.Contracts.Attempt
open ProvableZdr.Spec ProvableZdr.Spec.Gate LinuxUser LinuxUserPrelude

set_option quotPrecheck false
local notation "ModifyAttempt" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.modifyAttempt
local notation "Feed" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.feed
local notation "RequestStep" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.requestStep
local notation "FileStep" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.fileStep

/-- The PID-1 fork whose positive result is `tid`, at position `F`. -/
def ForkAt (edges : List Edge) (F : Nat) (tid : Tid) : Prop :=
  ∃ (x : Edge) (c : Call) (n : Int), edges[F]? = some x ∧ x.call = some c ∧ c.tid = pid1 ∧
    c.nr = 57 ∧ c.result = some n ∧ tid = ⟨n.toNat⟩

structure Closed (edges : List Edge) (pos : Nat) (q : Attempt) : Prop where
  begin : q.beginAt ≤ pos
  closeWindow : q.inputClosed = true → ∃ (p : PipeId) (K : Nat) (x : Edge) (c : Call),
    q.pipes[0]? = some p ∧ q.beginAt ≤ K ∧ K ≤ pos ∧ edges[K]? = some x ∧
    x.call = some c ∧ c.tid = pid1 ∧ c.nr = 3 ∧ c.result = some 0 ∧
    x.before.external.pipeHasWriter p = true ∧ x.after.external.pipeHasWriter p = false
  fork : ∀ tid, q.child = some tid → q.inputClosed = true →
    ∃ (p : PipeId) (K : Nat) (x : Edge) (F : Nat), q.pipes[0]? = some p ∧ K ≤ F ∧ F ≤ pos ∧
      edges[K]? = some x ∧ x.after.external.pipeHasWriter p = false ∧ ForkAt edges F tid ∧
      q.beginAt ≤ F ∧ ∀ f, q.finishAt = some f → F ≤ f
  clock : q.child.isSome = true → q.t.isSome = true
  allocation : ∀ p, q.pipes[0]? = some p → ∃ (n : Nat) (e : Edge) (c : Call),
    q.beginAt ≤ n ∧ n ≤ pos ∧ edges[n]? = some e ∧ e.call = some c ∧ c.tid = pid1 ∧ createdPipe e c = some p

namespace Closed
variable {edges : List Edge} {pos : Nat} {q : Attempt}

theorem close (h : Closed edges pos q) (closed : q.inputClosed = true) :
    ∃ (p : PipeId) (K : Nat) (x : Edge), q.pipes[0]? = some p ∧ K ≤ pos ∧
      edges[K]? = some x ∧ x.after.external.pipeHasWriter p = false := by
  obtain ⟨p,k,x,_,pipe,_,bound,atK,_,_,_,_,_,gone⟩ := h.closeWindow closed
  exact ⟨p,k,x,pipe,bound,atK,gone⟩

theorem of_eq {q' : Attempt} (h : Closed edges pos q) (b : q'.beginAt = q.beginAt)
    (f : q'.finishAt = q.finishAt) (ic : q'.inputClosed = q.inputClosed)
    (pp : q'.pipes = q.pipes) (c : q'.child = q.child) (t : q'.t = q.t) : Closed edges pos q' := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [b]; exact h.begin
  · rw [ic, pp, b]; exact h.closeWindow
  · intro tid child closed
    rw [c] at child
    rw [ic] at closed
    rw [pp, b, f]
    exact h.fork tid child closed
  · rw [c, t]; exact h.clock
  · rw [b, pp]; exact h.allocation

theorem mono {pos' : Nat} (h : Closed edges pos q) (le : pos ≤ pos') : Closed edges pos' q := by
  refine ⟨Nat.le_trans h.begin le, ?_, ?_, h.clock, ?_⟩
  · intro closed
    obtain ⟨p, K, x, c, pipe, low, bound, rest⟩ := h.closeWindow closed
    exact ⟨p, K, x, c, pipe, low, Nat.le_trans bound le, rest⟩
  · intro tid child closed
    obtain ⟨p, K, x, F, pipe, order, bound, rest⟩ := h.fork tid child closed
    exact ⟨p, K, x, F, pipe, order, Nat.le_trans bound le, rest⟩
  · intro p first
    obtain ⟨n,e,c,low,high,rest⟩ := h.allocation p first
    exact ⟨n,e,c,low,Nat.le_trans high le,rest⟩

theorem fresh (edges : List Edge) (pos : Nat) : Closed edges pos ({beginAt := pos} : Attempt) :=
  ⟨Nat.le_refl _, fun h => (by cases h), fun _ h => (by cases h), fun h => (by cases h), fun _ h => (by cases h)⟩

theorem finished (h : Closed edges pos q) : Closed edges pos {q with finishAt := some pos} := by
  refine ⟨h.begin, h.closeWindow, ?_, h.clock, h.allocation⟩
  intro tid child closed
  obtain ⟨p, K, x, F, pipe, order, bound, found, writer, fork, start, _⟩ := h.fork tid child closed
  exact ⟨p, K, x, F, pipe, order, bound, found, writer, fork, start,
    fun f eq => Option.some.inj eq ▸ bound⟩

theorem push_head {xs : Array PipeId} {p id : PipeId} (h : xs[0]? = some p) :
    (xs.push id)[0]? = some p := by
  obtain ⟨lt, _⟩ := Array.getElem?_eq_some_iff.mp h
  rw [Array.getElem?_push, if_neg (Nat.ne_of_lt lt)]
  exact h

theorem pipes_push (h : Closed edges pos q) {e : Edge} {c : Call} {id : PipeId}
    (edge : edges[pos]? = some e) (call : e.call = some c) (who : c.tid = pid1)
    (created : createdPipe e c = some id) :
    Closed edges pos {q with pipes := q.pipes.push id} := by
  refine ⟨h.begin, ?_, ?_, h.clock, ?_⟩
  · intro closed
    obtain ⟨p, K, x, c, pipe, rest⟩ := h.closeWindow closed
    exact ⟨p, K, x, c, push_head pipe, rest⟩
  · intro tid child closed
    obtain ⟨p, K, x, F, pipe, rest⟩ := h.fork tid child closed
    exact ⟨p, K, x, F, push_head pipe, rest⟩
  · intro p first
    change (q.pipes.push id)[0]? = some p at first
    rw [Array.getElem?_push] at first
    split at first
    · cases first
      exact ⟨pos,e,c,h.begin,Nat.le_refl _,edge,call,who,created⟩
    · exact h.allocation p first

/-- The close of the input pipe's write end: recorded only before the start time, with the
writer test read in the edge's target state. -/
theorem close_set (h : Closed edges pos q) {id : PipeId} {e : Edge} (early : q.t = none)
    (pipe : q.pipes[0]? = some id) (cur : edges[pos]? = some e)
    {c : Call} (call : e.call = some c) (who : c.tid = pid1) (nr : c.nr = 3) (res : c.result = some 0)
    (had : e.before.external.pipeHasWriter id = true) (writer : e.after.external.pipeHasWriter id = false) :
    Closed edges pos {q with inputClosed := true} := by
  refine ⟨h.begin, fun _ => ⟨id, pos, e, c, pipe, h.begin, Nat.le_refl _, cur, call, who, nr, res, had, writer⟩, ?_, h.clock, h.allocation⟩
  intro tid child _
  have started := h.clock (by rw [show q.child = some tid from child]; rfl)
  rw [early] at started
  cases started

theorem clock_set (h : Closed edges pos q) (t : Nat) (pf : Bool) :
    Closed edges pos {q with t := some t, parentFailed := pf} :=
  ⟨h.begin, h.closeWindow, h.fork, fun _ => rfl, h.allocation⟩

theorem child_set_pos (h : Closed edges pos q) (open_ : q.finishAt = none)
    (started : q.t.isSome = true) {e : Edge} {c : Call}
    {n : Int} (cur : edges[pos]? = some e) (call : e.call = some c) (who : c.tid = pid1)
    (nr : c.nr = 57) (res : c.result = some n) (pf : Bool) :
    Closed edges pos {q with child := some ⟨n.toNat⟩, parentFailed := pf} := by
  refine ⟨h.begin, h.closeWindow, ?_, fun _ => started, h.allocation⟩
  intro tid child closed
  obtain ⟨p, K, x, pipe, bound, found, writer⟩ := h.close closed
  exact ⟨p, K, x, pos, pipe, bound, Nat.le_refl _, found, writer,
    ⟨e, c, n, cur, call, who, nr, res, (Option.some.inj child).symm⟩, h.begin,
    fun f eq => by rw [show q.finishAt = none from open_] at eq; cases eq⟩

theorem child_set (h : Closed edges pos q) (open_ : q.finishAt = none)
    (started : q.t.isSome = true) {e : Edge} {c : Call}
    {n : Int} (cur : edges[pos]? = some e) (call : e.call = some c) (who : c.tid = pid1)
    (nr : c.nr = 57) (res : c.result = some n) (pf : Bool) :
    Closed edges pos {q with child := if n > 0 then some ⟨n.toNat⟩ else none, parentFailed := pf} := by
  by_cases positive : n > 0
  · simpa only [if_pos positive] using h.child_set_pos open_ started cur call who nr res pf
  · refine ⟨h.begin, h.closeWindow, ?_, fun some => ?_, h.allocation⟩
    · intro tid child _
      simp only [if_neg positive] at child
      cases child
    · simp only [if_neg positive] at some
      cases some

theorem child_none (h : Closed edges pos q) (pf : Bool) :
    Closed edges pos {q with child := none, parentFailed := pf} :=
  ⟨h.begin, h.closeWindow, fun _ child _ => (by cases child), fun some => (by cases some), h.allocation⟩

end Closed

/-- The monitor invariant while observing the edge `e` at position `p`. -/
structure CloseRec (edges : List Edge) (e : Edge) (p : Nat) (a : Monitor) : Prop where
  wit : ∀ (i : Nat) (q : Attempt), a.attempts[i]? = some q → Closed edges p q
  open_ : ∀ (i : Nat) (q : Attempt), a.active = some i → a.attempts[i]? = some q → q.finishAt = none
  pos_eq : a.pos = p
  cur : edges[p]? = some e

namespace CloseRec
variable {edges : List Edge} {e : Edge} {p : Nat} {a : Monitor}

theorem congr {b : Monitor} (h : CloseRec edges e p a) (attempts : b.attempts = a.attempts)
    (active : b.active = a.active) (pos : b.pos = a.pos) : CloseRec edges e p b := by
  refine ⟨?_, ?_, ?_, h.cur⟩
  · intro i q found; rw [attempts] at found; exact h.wit i q found
  · intro i q act found; rw [active] at act; rw [attempts] at found; exact h.open_ i q act found
  · rw [pos]; exact h.pos_eq

theorem modify_at {f : Attempt → Attempt} {i : Nat} {q : Attempt} (h : CloseRec edges e p a)
    (act : a.active = some i) (found : a.attempts[i]? = some q)
    (w : Closed edges p (f q)) (fin : (f q).finishAt = q.finishAt) :
    CloseRec edges e p (ModifyAttempt a f) := by
  refine ⟨?_, ?_, ?_, h.cur⟩
  · intro j q' found'
    rw [modifyAttempt_get] at found'
    split at found'
    · rename_i actj
      rw [act] at actj; cases actj
      rw [found] at found'
      cases found'
      exact w
    · exact h.wit j q' found'
  · intro j q' act' found'
    rw [modifyAttempt_active] at act'
    rw [modifyAttempt_get, if_pos act'] at found'
    rw [act] at act'; cases act'
    rw [found] at found'
    cases found'
    rw [fin]; exact h.open_ i q act found
  · rw [modifyAttempt_pos]; exact h.pos_eq

theorem modify_gen (h : CloseRec edges e p a) (f : Attempt → Attempt)
    (w : ∀ q, Closed edges p q → Closed edges p (f q)) (fin : ∀ q, (f q).finishAt = q.finishAt) :
    CloseRec edges e p (ModifyAttempt a f) := by
  cases act : a.active with
  | none =>
    refine h.congr ?_ ?_ (modifyAttempt_pos a f) <;> rw [modifyAttempt_def] <;> split <;> simp_all
  | some i =>
    cases found : a.attempts[i]? with
    | none =>
      refine h.congr ?_ (modifyAttempt_active a f) (modifyAttempt_pos a f)
      apply Array.ext_getElem?
      intro j
      rw [modifyAttempt_get]
      split
      · rename_i actj; rw [act] at actj; cases actj; simp [found]
      · rfl
    | some q => exact h.modify_at act found (w q (h.wit i q found)) (fin q)

theorem finish_gen {b : Monitor} (h : CloseRec edges e p b) (b' : Monitor)
    (att : b'.attempts = (ModifyAttempt b (fun q => {q with finishAt := some b.pos})).attempts)
    (act : b'.active = none) (pos : b'.pos = b.pos) : CloseRec edges e p b' := by
  refine ⟨?_, ?_, ?_, h.cur⟩
  · intro j q' found'
    rw [att, modifyAttempt_get] at found'
    split at found'
    · rename_i actj
      obtain ⟨q, found, rfl⟩ := Option.map_eq_some_iff.mp found'
      rw [h.pos_eq]
      exact (h.wit j q found).finished
    · exact h.wit j q' found'
  · intro j q' act'; rw [act] at act'; cases act'
  · rw [pos]; exact h.pos_eq

theorem push_gen (h : CloseRec edges e p a) (b' : Monitor)
    (att : b'.attempts = a.attempts.push {beginAt := a.pos}) (act : b'.active = some a.attempts.size)
    (pos : b'.pos = a.pos) : CloseRec edges e p b' := by
  refine ⟨?_, ?_, ?_, h.cur⟩
  · intro j q found
    rw [att] at found
    simp only [Array.getElem?_push] at found
    split at found
    · cases found; rw [h.pos_eq]; exact Closed.fresh edges p
    · exact h.wit j q found
  · intro j q act' found
    rw [act, Option.some.injEq] at act'
    subst act'
    rw [att] at found
    simp [Array.getElem?_push] at found
    subst found; rfl
  · rw [pos]; exact h.pos_eq

theorem feed (h : CloseRec edges e p a) (input : Input) : CloseRec edges e p (Feed a input) := by
  rw [feed_def]
  simp only [Id.run]
  repeat' split
  all_goals first
    | exact h.congr rfl rfl rfl
    | exact push_gen h _ rfl (by show some _ = _; simp_all) rfl
    | exact push_gen h _ rfl (by show some _ = _; simp_all) (modifyAttempt_pos _ _)
    | (refine finish_gen (b := ?B) ?h _ ?att ?act ?pos
       case att => rfl
       case act => rfl
       case pos => exact modifyAttempt_pos _ _
       all_goals exact h.congr rfl rfl rfl)

theorem acceptBytes (h : CloseRec edges e p a) (bs : ByteArray) :
    CloseRec edges e p (acceptBytes a bs) := by
  unfold ProvableZdr.Spec.Gate.acceptBytes
  simp only [Id.run]
  repeat' split
  all_goals first
    | exact h.congr rfl rfl rfl
    | (refine modify_gen ?h _ ?w ?fin
       case w => intro q w; exact w.of_eq rfl rfl rfl rfl rfl rfl
       case fin => intro q; rfl
       all_goals exact h.congr rfl rfl rfl)

theorem fileStep (h : CloseRec edges e p a) {e' : Edge} {c : Call} {n : Int} :
    CloseRec edges e p (FileStep a e' c n) := by
  rw [fileStep_def]
  simp only [Id.run]
  repeat' split
  all_goals first
    | exact h
    | exact h.congr rfl rfl rfl
    | exact h.feed _
    | (refine CloseRec.feed ?_ _; exact h.congr rfl rfl rfl)

end CloseRec

theorem started_of {q : Attempt} {n : Int} (h : ¬((n == 0 || q.t.isNone || q.child.isSome) = true)) :
    q.t.isSome = true := by
  cases ht : q.t <;> simp_all

theorem early_of {q : Attempt} (h : q.t.isNone = true) : q.t = none := by
  cases ht : q.t <;> simp_all

theorem pipes0_of {q : Attempt} {id : PipeId} {b : Bool} (h : (q.pipes[0]? == some id && b) = true) :
    q.pipes[0]? = some id := by
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact h.1

theorem no_writer_of {x y w : Bool} (h : ¬((x || y || w) = true)) : w = false := by
  cases w <;> simp_all

private theorem has_writer_of {x y w : Bool} (h : ¬((x || !y || w) = true)) : y = true := by
  cases y <;> simp_all

private theorem matched_close_result {c : Call} {n : Int} (res : c.result = some n)
    (guard : (c.nr == 3 && n == 0) = true) : c.nr = 3 ∧ c.result = some 0 := by
  simp only [Bool.and_eq_true, beq_iff_eq] at guard
  exact ⟨guard.1, guard.2 ▸ res⟩

namespace CloseRec
variable {edges : List Edge} {e : Edge} {p : Nat} {a : Monitor}

set_option maxHeartbeats 4000000 in
/-- One request step keeps the invariant. -/
theorem requestStep (h : CloseRec edges e p a) {q : Attempt} {c : Call} {n : Int} {i : Nat}
    (act : a.active = some i) (found : a.attempts[i]? = some q) (call : e.call = some c)
    (who : ¬(c.tid != pid1) = true) (res : c.result = some n) :
    CloseRec edges e p (RequestStep a q e c n) := by
  have who' : c.tid = pid1 := by simpa using who
  have hq := h.wit i q found
  have open_ := h.open_ i q act found
  have cur := h.cur
  rw [requestStep_def]
  generalize requestDeadlines = rd
  dsimp only [Id.run]
  repeat' split
  all_goals first
    | exact h
    | exact h.congr rfl rfl rfl
    | exact h.feed _
    | (refine CloseRec.feed ?_ _; exact h.congr rfl rfl rfl)
    | (refine h.modify_at act found ?_ ?_ <;> first | rfl | exact hq.of_eq rfl rfl rfl rfl rfl rfl)
    | (refine CloseRec.feed ?_ _
       refine h.modify_at act found ?_ ?_ <;> first | rfl | exact hq.of_eq rfl rfl rfl rfl rfl rfl)
    | (refine CloseRec.feed ?_ _
       refine CloseRec.congr (a := ModifyAttempt a (fun x => {x with kill := some n, cleanupKilled := true}))
         ?_ rfl rfl rfl
       refine h.modify_at act found ?_ ?_ <;> first | rfl | exact hq.of_eq rfl rfl rfl rfl rfl rfl)
    | (refine h.modify_at act found ?_ ?_ <;> first | rfl | exact hq.pipes_push cur call who' ‹_›)
    | (refine CloseRec.feed ?_ _
       refine h.modify_at act found ?_ ?_ <;> first | rfl | exact hq.clock_set _ _)
    | (refine CloseRec.feed ?_ _
       refine h.modify_at act found ?_ ?_ <;> first | rfl |
         exact hq.child_set_pos open_ (started_of ‹_›) cur call who' ‹_› res _)
    | (refine CloseRec.feed ?_ _
       refine h.modify_at act found ?_ ?_ <;> first | rfl | exact hq.child_none _)
    | (refine CloseRec.feed ?_ _
       refine h.modify_at act found ?_ ?_ <;> first | rfl |
         exact hq.child_set open_ (started_of ‹_›) cur call who' ‹_› res _)
    | (refine h.modify_at act found ?_ ?_ <;> first | rfl |
         exact hq.close_set (early_of ‹_›) (pipes0_of ‹_›) cur call who'
           (matched_close_result res ‹_›).1 (matched_close_result res ‹_›).2
           (has_writer_of ‹_›) (no_writer_of ‹_›))

end CloseRec

/-! ### Across `observe` -/

section
variable {edges : List Edge} {e : Edge} {p : Nat}

theorem close_forIn {α : Type} (L : List α) (init : Monitor) (body : α → Monitor → Id (ForInStep Monitor))
    (h0 : CloseRec edges e p init)
    (hb : ∀ x b, CloseRec edges e p b → CloseRec edges e p (ForInStep.value (body x b))) :
    CloseRec edges e p (forIn L init body) := by
  induction L generalizing init with
  | nil => rw [List.forIn_nil]; exact h0
  | cons x xs ih =>
    rw [List.forIn_cons]
    have hx := hb x init h0
    revert hx
    generalize body x init = r
    intro hx
    cases r with
    | done b => exact hx
    | yield b => exact ih b hx

theorem close_bind_forIn {α : Type} (L : List α) (init : Monitor) (body : α → Monitor → Id (ForInStep Monitor))
    (k : Monitor → Id Monitor) (h0 : CloseRec edges e p init)
    (hb : ∀ x b, CloseRec edges e p b → CloseRec edges e p (ForInStep.value (body x b)))
    (hk : ∀ b, CloseRec edges e p b → CloseRec edges e p (k b)) :
    CloseRec edges e p (bind (forIn L init body) k) :=
  hk _ (close_forIn L init body h0 hb)

theorem close_have_jp0 {v : PUnit → Id Monitor} {body : (PUnit → Id Monitor) → Id Monitor}
    (hv : ∀ r, CloseRec edges e p (v r))
    (hb : ∀ J : PUnit → Id Monitor, (∀ r, CloseRec edges e p (J r)) → CloseRec edges e p (body J)) :
    CloseRec edges e p (have J := v; body J) := hb v hv

theorem close_have_jp1 {v : PUnit → Monitor → Id Monitor} {body : (PUnit → Monitor → Id Monitor) → Id Monitor}
    (hv : ∀ r b, CloseRec edges e p b → CloseRec edges e p (v r b))
    (hb : ∀ J : PUnit → Monitor → Id Monitor,
      (∀ r b, CloseRec edges e p b → CloseRec edges e p (J r b)) → CloseRec edges e p (body J)) :
    CloseRec edges e p (have J := v; body J) := hb v hv

theorem close_have {β : Sort _} {v : β} {body : β → Id Monitor} (hb : CloseRec edges e p (body v)) :
    CloseRec edges e p (have x := v; body x) := hb

theorem close_ite {c : Prop} [Decidable c] {t el : Id Monitor} (ht : c → CloseRec edges e p t)
    (he : ¬c → CloseRec edges e p el) : CloseRec edges e p (if c then t else el) := by
  by_cases h : c
  · rw [if_pos h]; exact ht h
  · rw [if_neg h]; exact he h

theorem close_pure {x : Monitor} (h : CloseRec edges e p x) : CloseRec edges e p (pure x : Id Monitor) := h

theorem CloseRec.feed_of {b : Monitor} (h : CloseRec edges e p b) (b' : Monitor)
    (att : b'.attempts = b.attempts) (act : b'.active = b.active) (pos : b'.pos = b.pos)
    (input : Input) : CloseRec edges e p (Feed b' input) :=
  (h.congr att act pos).feed input
end

open Lean Meta Elab Tactic in
/-- `inv_have_step` for `CloseRec`. -/
elab "close_have_step" : tactic => do
  let g ← getMainGoal
  g.withContext do
  let tgt ← instantiateMVars (← g.getType)
  let some arg := (if tgt.isAppOfArity ``CloseRec 4 then some tgt.appArg! else none)
    | throwError "close_have_step: goal is not CloseRec _"
  let (v, body) ← match arg with
    | .letE n t v b _ => pure (v, Expr.lam n t b .default)
    | _ =>
      if arg.isAppOfArity ``letFun 4 then pure (arg.getArg! 2, arg.getArg! 3)
      else throwError "close_have_step: not a have"
  let vty ← whnfR (← inferType v)
  let lemma ← match vty with
    | .forallE _ _ (.forallE _ _ _ _) _ => pure ``close_have_jp1
    | .forallE _ _ _ _ => pure ``close_have_jp0
    | _ => pure ``close_have
  let ctx := [some (tgt.getArg! 0), some (tgt.getArg! 1), some (tgt.getArg! 2)]
  let e ← if lemma == ``close_have then mkAppOptM lemma (ctx ++ [none, some v, some body]).toArray
    else mkAppOptM lemma (ctx ++ [some v, some body]).toArray
  let gs ← g.apply e
  replaceMainGoal gs

open Lean Meta Elab Tactic in
elab "close_ite_step" : tactic => do
  let g ← getMainGoal
  g.withContext do
  let tgt ← instantiateMVars (← g.getType)
  let some arg := (if tgt.isAppOfArity ``CloseRec 4 then some tgt.appArg! else none)
    | throwError "close_ite_step: goal is not CloseRec _"
  unless arg.isAppOfArity ``ite 5 do throwError "close_ite_step: not an if"
  let e ← mkAppOptM ``close_ite #[some (tgt.getArg! 0), some (tgt.getArg! 1), some (tgt.getArg! 2),
    some (arg.getArg! 1), some (arg.getArg! 2), some (arg.getArg! 3), some (arg.getArg! 4)]
  replaceMainGoal (← g.apply e)

open Lean Meta Elab Tactic in
elab "close_pure_step" : tactic => do
  let g ← getMainGoal
  g.withContext do
  let tgt ← instantiateMVars (← g.getType)
  let some arg := (if tgt.isAppOfArity ``CloseRec 4 then some tgt.appArg! else none)
    | throwError "close_pure_step: goal is not CloseRec _"
  unless arg.isAppOfArity ``Pure.pure 4 do throwError "close_pure_step: not pure"
  let e ← mkAppOptM ``close_pure #[some (tgt.getArg! 0), some (tgt.getArg! 1), some (tgt.getArg! 2),
    some (arg.getArg! 3)]
  replaceMainGoal (← g.apply e)

set_option maxHeartbeats 4000000 in
/-- Observing the edge at position `p` keeps the invariant. -/
theorem CloseRec.observe {model : Model} {edges : List Edge} {e : Edge} {p : Nat} {a : Monitor}
    (h : CloseRec edges e p a) : CloseRec edges e p (observe model a e) := by
  unfold ProvableZdr.Spec.Gate.observe
  unfold Id.run
  repeat close_have_step
  refine close_bind_forIn _ _ _ _ h ?_ ?_
  · intro op b hb
    try simp only []
    repeat' split
    all_goals try (exact hb)
    all_goals try (exact hb.congr rfl rfl rfl)
    all_goals try (exact hb.acceptBytes _)
  · intro b hb
    close_have_step
    split
    close_have_step
    · intro r b hb
      refine close_bind_forIn _ _ _ _ hb ?_ ?_
      · intro raw b' hb'
        exact hb'.feed (.nsm raw)
      · intro b hb
        repeat' (first
          | close_have_step
          | close_ite_step
          | close_pure_step
          | (intro)
          | (split))
        all_goals first
          | (exact hb)
          | (exact hb.congr rfl rfl rfl)
          | (exact hb.feed _)
          | (refine CloseRec.feed_of hb _ ?_ ?_ ?_ _ <;> rfl)
          | (refine CloseRec.feed_of (hb.feed .fatal) _ ?_ ?_ ?_ _ <;> rfl)
          | (exact hb.fileStep)
          | (apply CloseRec.requestStep hb <;> assumption)
          | (apply_assumption)
    · intro J hJ
      split
      · repeat close_have_step
        exact hJ _ _ (hb.congr rfl rfl rfl)
      · exact hJ _ _ hb

/-- The invariant between edges. -/
structure CloseAt (edges : List Edge) (a : Monitor) : Prop where
  wit : ∀ (i : Nat) (q : Attempt), a.attempts[i]? = some q → Closed edges a.pos q
  open_ : ∀ (i : Nat) (q : Attempt), a.active = some i → a.attempts[i]? = some q → q.finishAt = none
  pos : a.pos ≤ edges.length

theorem closeAt_monitor (model : Model) (tr : Trace) : CloseAt tr.edges (monitor model tr) := by
  unfold monitor
  suffices step : ∀ (pre rest : List Edge) (a : Monitor), tr.edges = pre ++ rest → a.pos = pre.length →
      CloseAt tr.edges a →
      CloseAt tr.edges (rest.foldl (fun a e => {(observe model a e) with pos := a.pos + 1}) a) from
    step [] tr.edges {} rfl rfl ⟨by simp, by simp, by simp⟩
  intro pre rest
  induction rest generalizing pre with
  | nil =>
    intro a _ _ h
    simpa only [List.foldl_nil] using h
  | cons e rest ih =>
    intro a split pos h
    have len := congrArg List.length split
    simp only [List.length_append, List.length_cons] at len
    have cur : tr.edges[a.pos]? = some e := by rw [split, pos]; simp
    have r : CloseRec tr.edges e a.pos a := ⟨h.wit, h.open_, rfl, cur⟩
    have r' := r.observe (model := model)
    rw [List.foldl_cons]
    refine ih (pre ++ [e]) _ (by rw [split]; simp) (by show a.pos + 1 = _; simp [pos]) ⟨?_, ?_, ?_⟩
    · intro i q found
      exact (r'.wit i q found).mono (by show a.pos ≤ a.pos + 1; omega)
    · exact r'.open_
    · show a.pos + 1 ≤ tr.edges.length
      omega

/-- The edge after which the recorded input pipe of an attempt has no writer. -/
theorem input_close_of_record {model : Model} {tr : Trace} {i : Nat} {q : Attempt}
    (index : (monitor model tr).attempts[i]? = some q) (closed : q.inputClosed = true) :
    ∃ (source : PipeId) (K : Nat) (x : Edge), q.pipes[0]? = some source ∧ tr.edges[K]? = some x ∧
      x.after.external.pipeHasWriter source = false := by
  obtain ⟨p, K, x, pipe, _, found, writer⟩ := ((closeAt_monitor model tr).wit i q index).close closed
  exact ⟨p, K, x, pipe, found, writer⟩

end ProvableZdr.Gate.Contracts.Attempt
