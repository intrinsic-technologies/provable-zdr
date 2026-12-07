import ProvableZdr.Gate.Proof.Sub.Pid1Entries.ReplyIndex
import ProvableZdr.Gate.Proof.Launch.AttemptStepHistory
import ProvableZdr.Gate.Contracts.Attempt.Observe

/-! # Byte zero of a frame at the monitor

The monitor counts the bytes of the frame in flight in `sentBytes`. Only `acceptBytes` raises the
count, and only while the session sends; `feed` clears it when the send completes (`.sent`).
* `idle_monAt`: in a phase that neither sends nor is terminal, the count is zero.
* `zero_entry`: an edge from such a phase leaves the count zero.
* `observe_reset`: after an edge on which PID 1 completes a session write (`Completes`), a valid
  monitor counts no byte.
* `zero_suffix`: across edges whose counted streams carry no byte, a zero count stays zero.
* `terminal_suffix`: a terminal phase stays terminal.
* `last_where`: the last edge of a history with a property. -/

namespace ProvableZdr.Gate.Proof.QuietRest.ParentWire.FrameIdle
open Spec Spec.Gate
open Contracts.Attempt (modifyAttempt_def feed_def requestStep_def fileStep_def modifyAttempt_session
  advance_def pause_def reading_def step_eq_advance)
open Launch (isTerminalPhase isTerminalPhase_step)

set_option quotPrecheck false
local notation "ModifyAttempt" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.modifyAttempt
local notation "Feed" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.feed
local notation "RequestStep" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.requestStep
local notation "FileStep" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.fileStep
local notation "Advance" => privconst% ProvableZdr.Spec.Gate.Session ProvableZdr.Spec.Gate.advance
local notation "Reading" => privconst% ProvableZdr.Spec.Gate.Session ProvableZdr.Spec.Gate.reading

private theorem id_pure {α : Type} (x : α) : (pure x : Id α) = x := rfl

/-- The session sends a frame. -/
def Sends (p : Phase) : Prop := ∃ f nx, p = .sending f nx

/-- The monitor's peer for the descriptor of the edge's call. -/
def peerOf (m : Model) (e : Edge) : Option (Nat × Nat) :=
  (e.call.bind (e.callFile ·)).bind (m.vsock.peer e.before)

/-- PID 1 completes a write on the session peer: the monitor feeds `.sent` on this edge. -/
def Completes (m : Model) (e : Edge) : Prop :=
  ∃ c n, e.call = some c ∧ c.tid = pid1 ∧ c.nr = 1 ∧ c.result = some n ∧ peerOf m e = some (3,5000)

/-! ## One `feed` and one `acceptBytes` -/

theorem modify_sent (a : Monitor) (f : Attempt → Attempt) :
    (ModifyAttempt a f).sentBytes = a.sentBytes := by
  rw [modifyAttempt_def]; split <;> rfl

theorem feed_session (a : Monitor) (i : Input) : (Feed a i).session = step a.session i := by
  rw [feed_def]
  simp only [Id.run]
  repeat' split
  all_goals first
    | rfl
    | exact modifyAttempt_session _ _
    | (simp_all; done)

/-- `feed` clears the count or keeps it. -/
private theorem feed_sent (a : Monitor) (i : Input) :
    (Feed a i).sentBytes = 0 ∨ (Feed a i).sentBytes = a.sentBytes := by
  rw [feed_def]
  simp only [Id.run]
  repeat' split
  all_goals first
    | exact .inl rfl
    | exact .inr rfl
    | (left; simp [id_pure, modify_sent]; done)
    | (right; simp [id_pure, modify_sent]; done)
    | (simp_all [id_pure, modify_sent]; done)

/-- `feed` keeps the count unless a send completes. -/
theorem feed_keep (a : Monitor) (i : Input) (keep : ¬ Sends a.session.phase ∨ ∀ c, i ≠ .sent c) :
    (Feed a i).sentBytes = a.sentBytes := by
  rw [feed_def]
  simp only [Id.run]
  repeat' split
  all_goals first
    | rfl
    | (simp [id_pure, modify_sent]; done)
    | (rcases keep with k | k <;> simp_all [Sends, id_pure, modify_sent])

/-- A completed send clears the count. -/
theorem feed_reset {a : Monitor} {f nx} (hp : a.session.phase = .sending f nx) (c : Bool) :
    (Feed a (.sent c)).sentBytes = 0 := by
  rw [feed_def]
  simp only [Id.run, hp]
  repeat' split
  all_goals first
    | rfl
    | (simp [id_pure, modify_sent]; done)
    | (simp_all [id_pure, modify_sent]; done)

/-- Away from `.sent`, a sending session keeps its frame or pauses. -/
theorem step_sending {s : Session} {f nx} (hp : s.phase = .sending f nx) (i : Input)
    (ns : ∀ c, i ≠ .sent c) :
    (step s i).phase = .sending f nx ∨ isTerminalPhase (step s i).phase = true := by
  have adv : (Advance s i).phase = .sending f nx ∨ (Advance s i).phase = .truncating := by
    rw [advance_def]
    cases i with
    | sent c => exact (ns c rfl).elim
    | _ => simp [hp, pause_def]
  have rd : Reading (Advance s i).phase = false := by
    rcases adv with e | e <;> rw [e] <;> first | rfl | simp [reading_def]
  rw [step_eq_advance s i rd]
  rcases adv with e | e
  · exact .inl e
  · exact .inr (by rw [e]; rfl)

theorem accept_session (a : Monitor) (bs : ByteArray) : (acceptBytes a bs).session = a.session := by
  unfold acceptBytes
  simp only [Id.run]
  repeat' split
  all_goals first
    | rfl
    | exact modifyAttempt_session _ _

/-- `acceptBytes` adds the bytes to the count or keeps it. -/
private theorem accept_sent (a : Monitor) (bs : ByteArray) :
    (acceptBytes a bs).sentBytes = a.sentBytes ∨ (acceptBytes a bs).sentBytes = a.sentBytes + bs.size := by
  unfold acceptBytes
  simp only [Id.run]
  repeat' split
  all_goals first
    | exact .inl rfl
    | exact .inr rfl
    | (right; simp [id_pure, modify_sent]; done)
    | (right; rfl)

/-- Outside a send `acceptBytes` only rejects. -/
theorem accept_idle (a : Monitor) (bs : ByteArray) (ns : ¬ Sends a.session.phase) :
    (acceptBytes a bs).sentBytes = a.sentBytes := by
  unfold acceptBytes
  simp only [Id.run]
  split
  · rename_i heq
    exact (ns ⟨_, _, heq⟩).elim
  · rfl

/-! ## A property every monitor step keeps -/

/-- A property of the monitor that reads only the session and the count, and that `feed` keeps. -/
structure Keeps (P : Monitor → Prop) : Prop where
  congr : ∀ {a b : Monitor}, P a → b.session = a.session → b.sentBytes = a.sentBytes → P b
  feed : ∀ {a : Monitor} (i : Input), P a → P (Feed a i)

theorem Keeps.modify {P : Monitor → Prop} (K : Keeps P) {a : Monitor} (h : P a) (f : Attempt → Attempt) :
    P (ModifyAttempt a f) :=
  K.congr h (modifyAttempt_session a f) (modify_sent a f)

local macro "keeps_leaf " K:ident h:ident : tactic => `(tactic| first
  | exact $h
  | exact ($K).congr $h rfl rfl
  | exact ($K).modify $h _
  | exact ($K).feed _ $h
  | exact ($K).feed _ (($K).modify $h _)
  | exact ($K).feed _ (($K).feed _ $h)
  | exact ($K).feed _ (($K).congr (($K).modify $h _) rfl rfl)
  | exact ($K).congr (($K).feed _ $h) rfl rfl
  | exact ($K).feed _ (($K).congr $h rfl rfl)
  | exact ($K).feed _ (($K).congr (($K).feed _ $h) rfl rfl))

set_option maxHeartbeats 2000000 in
theorem Keeps.requestStep {P : Monitor → Prop} (K : Keeps P) {a : Monitor} {q : Attempt} {e : Edge}
    {c : Call} {n : Int} (h : P a) : P (RequestStep a q e c n) := by
  rw [requestStep_def]
  generalize requestDeadlines = rd
  dsimp only [Id.run]
  repeat' split
  all_goals keeps_leaf K h

theorem Keeps.fileStep {P : Monitor → Prop} (K : Keeps P) {a : Monitor} {e : Edge} {c : Call} {n : Int}
    (h : P a) : P (FileStep a e c n) := by
  rw [fileStep_def]
  simp only [Id.run]
  repeat' split
  all_goals keeps_leaf K h

/-- `forIn` over a list keeps a loop property that each member's body keeps; the continuation
turns it into the final property. -/
theorem inv_bind_forIn_mem {P Q : Monitor → Prop} {α : Type} (L : List α) (init : Monitor)
    (body : α → Monitor → Id (ForInStep Monitor)) (k : Monitor → Id Monitor) (h0 : Q init)
    (hb : ∀ x ∈ L, ∀ b, Q b → Q (ForInStep.value (body x b))) (hk : ∀ b, Q b → P (k b)) :
    P (bind (forIn L init body) k) := by
  apply hk
  induction L generalizing init with
  | nil => rw [List.forIn_nil]; exact h0
  | cons x xs ih =>
    rw [List.forIn_cons]
    have hx := hb x List.mem_cons_self init h0
    revert hx
    generalize body x init = r
    intro hx
    cases r with
    | done b => exact hx
    | yield b => exact ih b hx (fun y mem => hb y (List.mem_cons_of_mem _ mem))

set_option maxHeartbeats 4000000 in
/-- One edge keeps the property when `acceptBytes` keeps it for each stream the monitor counts.
Streams are counted before any input, so the session is still the edge's first. -/
theorem Keeps.observe {P : Monitor → Prop} (K : Keeps P) {model : Model} {a : Monitor} {e : Edge}
    (accept : ∀ id bs, SocketOp.stream id bs ∈ e.events.filterMap model.vsock.output →
      peerOf model e = some (3,5000) → ∀ b, P b → b.session = a.session → P (acceptBytes b bs))
    (h : P a) : P (observe model a e) := by
  unfold ProvableZdr.Spec.Gate.observe
  unfold Id.run
  repeat inv_have_step
  refine inv_bind_forIn_mem (P := P) (Q := fun b => P b ∧ b.session = a.session) _ _ _ _ ⟨h, rfl⟩ ?_ ?_
  · intro op mem b hb
    try simp only []
    repeat' split
    all_goals first
      | exact hb
      | exact ⟨K.congr hb.1 rfl rfl, hb.2⟩
      | (subst_vars
         exact ⟨accept _ _ mem (beq_iff_eq.mp (by assumption)) _ hb.1 hb.2,
           (accept_session _ _).trans hb.2⟩)
  · intro b hb
    inv_have_step
    split
    inv_have_step
    · intro r b hb
      refine Contracts.Attempt.inv_bind_forIn _ _ _ _ hb ?_ ?_
      · intro raw b' hb'
        exact K.feed (.nsm raw) hb'
      · intro b hb
        repeat' (first
          | inv_have_step
          | inv_ite_step
          | inv_pure_step
          | (intro)
          | (split))
        all_goals first
          | (exact K.fileStep hb)
          | (exact K.requestStep hb)
          | (keeps_leaf K hb)
          | (exact K.feed _ (K.congr (K.feed _ hb) rfl rfl))
          | (apply_assumption)
    · intro J hJ
      split
      · repeat inv_have_step
        exact hJ _ _ (K.congr hb.1 rfl rfl)
      · exact hJ _ _ hb.1

theorem monAt_append (m : Model) (g t : List Edge) :
    monAt m (g ++ t) = t.foldl (fun a e => {(observe m a e) with pos := a.pos + 1}) (monAt m g) := by
  simp only [monAt, monitor, List.foldl_append]

/-- A kept property passes along a suffix whose streams `acceptBytes` keeps it on. -/
theorem Keeps.suffix {P : Monitor → Prop} (K : Keeps P) {m : Model} {g : List Edge} (t : List Edge)
    (accept : ∀ e ∈ t, ∀ id bs, SocketOp.stream id bs ∈ e.events.filterMap m.vsock.output →
      peerOf m e = some (3,5000) → ∀ b, P b → P (acceptBytes b bs))
    (h : P (monAt m g)) : P (monAt m (g ++ t)) := by
  rw [monAt_append]
  generalize monAt m g = a at h
  induction t generalizing a with
  | nil => exact h
  | cons e rest ih =>
    rw [List.foldl_cons]
    exact ih (fun z mem => accept z (List.mem_cons_of_mem _ mem)) _
      (K.congr (K.observe (fun id bs str peer b hb _ => accept e List.mem_cons_self id bs str peer b hb) h)
        rfl rfl)

/-! ## Idle phases count no byte -/

/-- Outside a send and the terminal phases the count is zero. -/
def Idle (a : Monitor) : Prop :=
  ¬ Sends a.session.phase → isTerminalPhase a.session.phase = false → a.sentBytes = 0

theorem idle_keeps : Keeps Idle where
  congr {a b} h ses sent := by
    intro ns nt
    rw [ses] at ns nt
    rw [sent]
    exact h ns nt
  feed {a} i h := by
    intro ns nt
    rw [feed_session] at ns nt
    by_cases snd : Sends a.session.phase
    · obtain ⟨f, nx, hp⟩ := snd
      by_cases sent : ∃ c, i = .sent c
      · obtain ⟨c, rfl⟩ := sent
        exact feed_reset hp c
      · have ns' : ∀ c, i ≠ .sent c := fun c eq => sent ⟨c, eq⟩
        rcases step_sending hp i ns' with same | term
        · exact (ns ⟨f, nx, same⟩).elim
        · rw [term] at nt; cases nt
    · rw [feed_keep a i (.inl snd)]
      apply h snd
      cases ht : isTerminalPhase a.session.phase
      · rfl
      · rw [isTerminalPhase_step i ht] at nt; cases nt

theorem idle_accept {a : Monitor} (h : Idle a) (bs : ByteArray) : Idle (acceptBytes a bs) := by
  intro ns nt
  rw [accept_session] at ns nt
  rw [accept_idle a bs ns]
  exact h ns nt

/-- In a phase that neither sends nor is terminal, no frame byte is counted. -/
theorem idle_monAt (m : Model) (h : List Edge) : Idle (monAt m h) := by
  have base : Idle (monAt m []) := fun _ _ => rfl
  simpa using idle_keeps.suffix (g := []) h (fun _ _ _ _ _ _ b hb => idle_accept hb _) base

/-! ## Empty streams keep a zero count and the session stream -/

theorem zero_keeps : Keeps (fun a => a.sentBytes = 0) where
  congr {a b} h _ sent := sent.trans h
  feed {a} i h := by
    rcases feed_sent a i with z | same
    · exact z
    · exact same.trans h

/-- An edge from a phase that neither sends nor is terminal leaves a zero count zero. -/
theorem zero_entry {m : Model} {a : Monitor} (e : Edge) (ns : ¬ Sends a.session.phase)
    (zero : a.sentBytes = 0) : (observe m a e).sentBytes = 0 := by
  refine zero_keeps.observe (P := fun b => b.sentBytes = 0) ?_ zero
  intro id bs _ _ b hb same
  rw [accept_idle b bs (by rw [same]; exact ns)]
  exact hb

/-- Across edges whose counted streams carry no byte, a zero count stays zero. -/
theorem zero_suffix {m : Model} {g : List Edge} (t : List Edge)
    (empty : ∀ e ∈ t, ∀ id bs, SocketOp.stream id bs ∈ e.events.filterMap m.vsock.output →
      peerOf m e = some (3,5000) → bs = .empty)
    (zero : (monAt m g).sentBytes = 0) : (monAt m (g ++ t)).sentBytes = 0 := by
  refine zero_keeps.suffix (P := fun a => a.sentBytes = 0) t ?_ zero
  intro e mem id bs str peer b hb
  have nil : bs = .empty := empty e mem id bs str peer
  subst nil
  rcases accept_sent b .empty with same | more
  · exact same.trans hb
  · exact more.trans (by rw [hb]; rfl)

theorem terminal_keeps : Keeps (fun a => isTerminalPhase a.session.phase = true) where
  congr {a b} h ses _ := by rw [ses]; exact h
  feed {a} i h := by rw [feed_session]; exact isTerminalPhase_step i h

/-- A terminal phase stays terminal. -/
theorem terminal_suffix {m : Model} {g : List Edge} (t : List Edge)
    (term : isTerminalPhase (monAt m g).session.phase = true) :
    isTerminalPhase (monAt m (g ++ t)).session.phase = true :=
  terminal_keeps.suffix (P := fun a => isTerminalPhase a.session.phase = true) t
    (fun _ _ _ _ _ _ b hb => by rw [accept_session]; exact hb) term

/-! ## A completed session write resets the count -/

/-- A valid monitor counts no byte. -/
@[irreducible] def ResetOk (r : Monitor) : Prop := r.valid = true → r.sentBytes = 0

theorem res_bind_forIn {P : Monitor → Prop} {α : Type} (L : List α) (init : Monitor)
    (body : α → Monitor → Id (ForInStep Monitor)) (k : Monitor → Id Monitor) (hk : ∀ b, P (k b)) :
    P (bind (forIn L init body) k) := hk _

theorem res_have_jp1 {P : Monitor → Prop} {v : PUnit → Monitor → Id Monitor}
    {body : (PUnit → Monitor → Id Monitor) → Id Monitor} (hv : ∀ r b, P (v r b))
    (hb : ∀ J : PUnit → Monitor → Id Monitor, (∀ r b, P (J r b)) → P (body J)) :
    P (have J := v; body J) := hb v hv

open Lean Meta Elab Tactic in
/-- `inv_have_step` for a property that holds of every result: a join point taking the monitor
gets `res_have_jp1`. -/
elab "res_have_step" : tactic => do
  let g ← getMainGoal
  g.withContext do
  let tgt ← instantiateMVars (← g.getType)
  let .app pred arg := tgt | throwError "res_have_step: expected a monitor predicate"
  let (v, body) ← match arg with
    | .letE n t v b _ => pure (v, Expr.lam n t b .default)
    | _ =>
      if arg.isAppOfArity ``letFun 4 then pure (arg.getArg! 2, arg.getArg! 3)
      else throwError "res_have_step: not a have"
  let vty ← whnfR (← inferType v)
  let lemma ← match vty with
    | .forallE _ _ (.forallE _ _ _ _) _ => pure ``res_have_jp1
    | .forallE _ _ _ _ => pure ``Contracts.Attempt.inv_have_jp0
    | _ => pure ``Contracts.Attempt.inv_have
  let e ← if lemma == ``Contracts.Attempt.inv_have then mkAppOptM lemma #[some pred, none, some v, some body]
    else mkAppOptM lemma #[some pred, some v, some body]
  let gs ← g.apply e
  replaceMainGoal gs

set_option maxHeartbeats 4000000 in
/-- On an edge where PID 1 completes a write on the session peer the monitor feeds `.sent` last
or rejects: a valid result counts no byte. -/
theorem observe_reset {m : Model} {a : Monitor} {e : Edge} (done : Completes m e) :
    ResetOk (observe m a e) := by
  obtain ⟨c, n, hc, tid, nr, res, peer⟩ := done
  unfold peerOf at peer
  unfold ProvableZdr.Spec.Gate.observe
  unfold Id.run
  repeat res_have_step
  refine res_bind_forIn (P := ResetOk) _ _ _ _ ?_
  intro b
  dsimp only
  repeat' (first
    | inv_ite_step
    | inv_pure_step
    | (refine res_bind_forIn (P := ResetOk) _ _ _ _ ?_)
    | (intro; try dsimp only)
    | (split))
  all_goals first
    | (unfold ResetOk; intro hv; simp [id_pure] at hv; done)
    | (unfold ResetOk; intro _; exact feed_reset (by assumption) _)
    | (exfalso; simp_all; done)

/-! ## The last edge with a property -/

private theorem snoc_induction {motive : List Edge → Prop} (nil : motive [])
    (snoc : ∀ l a, motive l → motive (l ++ [a])) (l : List Edge) : motive l := by
  rw [← List.reverse_reverse l]
  induction l.reverse with
  | nil => exact nil
  | cons a r ih => rw [List.reverse_cons]; exact snoc _ a ih

private theorem nil_or_snoc (l : List Edge) : l = [] ∨ ∃ l' b, l = l' ++ [b] := by
  rcases List.eq_nil_or_concat l with h | ⟨l', b, h⟩
  · exact .inl h
  · exact .inr ⟨l', b, by rw [h, List.concat_eq_append]⟩

/-- The last edge `x` of a history with a property of its prefix and itself. -/
theorem last_where (R : List Edge → Edge → Prop) (h : List Edge)
    (exists_ : ∃ pre x post, h = pre ++ x :: post ∧ R pre x) :
    ∃ pre x post, h = pre ++ x :: post ∧ R pre x ∧
      ∀ a y b, post = a ++ y :: b → ¬ R (pre ++ x :: a) y := by
  induction h using snoc_induction with
  | nil =>
    obtain ⟨pre, x, post, eq, -⟩ := exists_
    simp at eq
  | snoc init e ih =>
    by_cases now : R init e
    · exact ⟨init, e, [], rfl, now, fun a y b eq => by simp at eq⟩
    · obtain ⟨pre, x, post, eq, r⟩ := exists_
      have earlier : ∃ pre x post, init = pre ++ x :: post ∧ R pre x := by
        rcases nil_or_snoc post with rfl | ⟨mid, last, rfl⟩
        · obtain ⟨rfl, hx⟩ := List.append_inj' eq rfl
          cases hx
          exact (now r).elim
        · have eq2 : init ++ [e] = (pre ++ x :: mid) ++ [last] := by rw [eq]; simp
          exact ⟨pre, x, mid, (List.append_inj' eq2 rfl).1, r⟩
      obtain ⟨pre', x', post', split, r', later⟩ := ih earlier
      refine ⟨pre', x', post' ++ [e], by rw [split]; simp, r', ?_⟩
      intro a y b eq'
      rcases nil_or_snoc b with rfl | ⟨b', z, rfl⟩
      · obtain ⟨rfl, hy⟩ := List.append_inj' eq' rfl
        cases hy
        rw [← split]
        exact now
      · have eq2 : post' ++ [e] = (a ++ y :: b') ++ [z] := by rw [eq']; simp
        exact later a y b' (List.append_inj' eq2 rfl).1

end ProvableZdr.Gate.Proof.QuietRest.ParentWire.FrameIdle
