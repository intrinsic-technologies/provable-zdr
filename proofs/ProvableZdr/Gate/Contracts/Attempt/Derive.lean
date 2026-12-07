import ProvableZdr.Gate.Contracts.Attempt.Child
import ProvableZdr.Gate.Contracts.Attempt.Premises

/-! `ChildFacts` from the attempt premises (SPEC §5.2 steps 4–5).

The derivation `childFacts_of` combines the three premises of `Attempt/Premises.lean`, what the
request monitor recorded about the attempt (`Recorded`, proved in `Attempt/History.lean`) and the
kernel's wait4 reap on one edge (`WaitReapStep`, proved in `Attempt/Wait.lean`). The lemmas before
it are about traces, `attemptEdges` positions and the frozen `deadlinePrefix`. -/
namespace ProvableZdr.Gate.Contracts.Attempt
open ProvableZdr.Spec ProvableZdr.Spec.Gate LinuxUser LinuxUserPrelude

set_option quotPrecheck false
local notation "ChildEdge" => privconst% ProvableZdr.Spec.Gate.Projection ProvableZdr.Spec.Gate.childEdge
local notation "Exits" => privconst% ProvableZdr.Spec.Gate.Projection ProvableZdr.Spec.Gate.exits
local notation "KillCall" => privconst% ProvableZdr.Spec.Gate.Projection ProvableZdr.Spec.Gate.killCall
local notation "StillAlive" => privconst% ProvableZdr.Spec.Gate.Projection ProvableZdr.Spec.Gate.stillAlive
local notation "DeliveredKill" => privconst% ProvableZdr.Spec.Gate.Projection ProvableZdr.Spec.Gate.deliveredKill

expose_eqn ProvableZdr.Spec.Gate.Projection ProvableZdr.Spec.Gate.killCall as killCall_def
expose_eqn ProvableZdr.Spec.Gate.Projection ProvableZdr.Spec.Gate.stillAlive as stillAlive_def
expose_eqn ProvableZdr.Spec.Gate.Projection ProvableZdr.Spec.Gate.deliveredKill as deliveredKill_def
expose_eqn ProvableZdr.Spec.Gate.Projection ProvableZdr.Spec.Gate.childEdge as childEdge_def

/-! ### Lists -/

theorem takeWhile_append_of_all {α : Type} {p : α → Bool} {l : List α} (m : List α)
    (all : ∀ x ∈ l, p x = true) : (l ++ m).takeWhile p = l ++ m.takeWhile p := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    rw [List.cons_append, List.takeWhile_cons_of_pos (all a (by simp)), ih (fun x mem => all x (by simp [mem]))]
    rfl

theorem takeWhile_append_of_lt {α : Type} {p : α → Bool} {l : List α} (m : List α)
    (short : (l.takeWhile p).length < l.length) : (l ++ m).takeWhile p = l.takeWhile p := by
  induction l with
  | nil => simp at short
  | cons a rest ih =>
    by_cases pa : p a = true
    · rw [List.cons_append, List.takeWhile_cons_of_pos pa, List.takeWhile_cons_of_pos pa]
      rw [List.takeWhile_cons_of_pos pa] at short
      simp only [List.length_cons] at short
      rw [ih (by omega)]
    · rw [List.cons_append, List.takeWhile_cons_of_neg pa, List.takeWhile_cons_of_neg pa]

theorem takeWhile_short_or_all {α : Type} (p : α → Bool) (l : List α) :
    (l.takeWhile p).length < l.length ∨ ∀ x ∈ l, p x = true := by
  induction l with
  | nil => exact .inr (by simp)
  | cons a rest ih =>
    by_cases pa : p a = true
    · rw [List.takeWhile_cons_of_pos pa]
      rcases ih with short | all
      · exact .inl (by simp only [List.length_cons]; omega)
      · refine .inr ?_
        intro x mem
        rcases List.mem_cons.mp mem with h | mem
        · subst h; exact pa
        · exact all x mem
    · left
      rw [List.takeWhile_cons_of_neg pa]
      simp

theorem drop_length_add_append {α : Type} (A L : List α) (n : Nat) :
    (A ++ L).drop (A.length + n) = L.drop n := by
  induction A with
  | nil => simp
  | cons a rest ih => simpa [Nat.succ_add] using ih

theorem drop_append_of_le {α : Type} {l₁ : List α} (l₂ : List α) {n : Nat} (h : n ≤ l₁.length) :
    (l₁ ++ l₂).drop n = l₁.drop n ++ l₂ := by
  induction l₁ generalizing n with
  | nil => simp at h; subst h; rfl
  | cons a rest ih =>
    cases n with
    | zero => rfl
    | succ n => simpa using ih (by simpa using h)

theorem head?_append_of_ne_nil {α : Type} {l : List α} (m : List α) (h : l ≠ []) :
    (l ++ m).head? = l.head? := by
  cases l with
  | nil => exact absurd rfl h
  | cons a rest => rfl

theorem takeWhile_all {α : Type} {p : α → Bool} {l : List α} (all : ∀ x ∈ l, p x = true) :
    l.takeWhile p = l := by
  simpa using takeWhile_append_of_all (l := l) [] all

/-- The element where `takeWhile` stops fails the predicate. -/
theorem drop_takeWhile_head {α : Type} {p : α → Bool} {l : List α} {x : α}
    (head : (l.drop (l.takeWhile p).length).head? = some x) : p x = false := by
  induction l with
  | nil => simp at head
  | cons a rest ih =>
    by_cases pa : p a = true
    · rw [List.takeWhile_cons_of_pos pa] at head
      exact ih (by simpa using head)
    · rw [List.takeWhile_cons_of_neg pa] at head
      simp at head
      subst head
      simpa using pa

theorem getLast?_take_succ {α : Type} {l : List α} {k : Nat} {x : α} (h : l[k]? = some x) :
    (l.take (k + 1)).getLast? = some x := by
  induction l generalizing k with
  | nil => simp at h
  | cons a rest ih =>
    cases k with
    | zero => simp at h; simp [h]
    | succ k =>
      have hr : rest[k]? = some x := by simpa using h
      have := ih hr
      rw [List.take_succ_cons, List.getLast?_cons, this]
      rfl

/-! ### Traces -/

theorem stateAfter_cons (s : KernelState) (x : Edge) (l : List Edge) :
    stateAfter s (x :: l) = stateAfter x.after l := by
  unfold stateAfter
  rw [List.getLast?_cons]
  cases h : l.getLast? <;> simp [h]

/-- Every edge of a trace is an accepted step. -/
theorem trace_step {s : KernelState} {ds : List Decision} {e : Edge} (mem : e ∈ (trace s ds).edges) :
    Engine.step P e.before e.decision = .next e.after e.events := by
  induction ds generalizing s with
  | nil => simp [trace] at mem
  | cons d ds ih =>
    unfold trace at mem
    split at mem
    · simp at mem
    · simp at mem
    · simp at mem
    · rename_i s' es step
      rcases List.mem_cons.mp mem with rfl | mem
      · exact step
      · exact ih mem

/-- The state before the `k`-th edge is the state after the first `k` edges. -/
theorem trace_before {s : KernelState} {ds : List Decision} {k : Nat} {e : Edge}
    (ek : (trace s ds).edges[k]? = some e) : e.before = stateAfter s ((trace s ds).edges.take k) := by
  induction ds generalizing s k with
  | nil => simp [trace] at ek
  | cons d ds ih =>
    unfold trace at ek ⊢
    split at ek
    · simp at ek
    · simp at ek
    · simp at ek
    · rename_i s' es step
      simp only at ek ⊢
      cases k with
      | zero => simp at ek; subst ek; simp [stateAfter]
      | succ k =>
        rw [List.take_succ_cons, stateAfter_cons]
        exact ih (by simpa using ek)

/-- Consecutive edges of a trace share their state. -/
theorem trace_chain {s : KernelState} {ds : List Decision} {k : Nat} {e e' : Edge}
    (ek : (trace s ds).edges[k]? = some e) (next : (trace s ds).edges[k + 1]? = some e') :
    e'.before = e.after := by
  rw [trace_before next]
  unfold stateAfter
  rw [getLast?_take_succ ek]
  rfl

/-! ### Edges and calls -/

theorem call_cases {e : Edge} {c : Call} (call : e.call = some c) :
    (∃ a, e.decision = .reply a ∧ e.before.external.current = some c.tid) ∨
      ∃ a, e.decision = .resume c.tid a := by
  obtain ⟨before, decision, after, events⟩ := e
  unfold Edge.call at call
  cases decision with
  | reply a =>
    simp only [Option.bind_eq_bind] at call
    cases cur : before.external.current with
    | none => simp [cur] at call
    | some t =>
      left
      refine ⟨a, rfl, ?_⟩
      simp only [cur, Option.bind_some] at call
      cases p : before.external.pendingSyscall? t with
      | none => simp [p] at call
      | some caller =>
        simp only [p, Option.bind_some, Option.pure_def, Option.bind_eq_some_iff, Option.some.injEq] at call
        obtain ⟨_, _, rfl⟩ := call
        rfl
  | resume t a =>
    right
    simp only [Option.bind_eq_bind] at call
    cases task : before.external.task? t with
    | none => simp [task] at call
    | some tk =>
      simp only [task, Option.bind_some] at call
      split at call
      · rename_i entry wait phase
        simp only [Option.pure_def, Option.bind_some, Option.bind_eq_some_iff, Option.some.injEq] at call
        obtain ⟨_, _, rfl⟩ := call
        exact ⟨a, rfl⟩
      · simp at call
  | _ => simp at call

/-- An edge with a call by another thread is not one of `tid`'s projected edges. -/
theorem childEdge_of_call {e : Edge} {c : Call} {tid : Tid} (call : e.call = some c) (other : c.tid ≠ tid) :
    ChildEdge tid e = false := by
  rw [childEdge_def]
  rcases call_cases call with ⟨a, d, cur⟩ | ⟨a, d⟩
  · rw [d]
    simp only [cur, Option.isNone_some, Bool.false_and, Bool.or_false, beq_eq_false_iff_ne, ne_eq,
      Option.some.injEq]
    exact other
  · rw [d]
    simpa using other

/-- A call is never taken while a child notification is owed with no task current. -/
theorem call_not_pending {e : Edge} {c : Call} (call : e.call = some c)
    (step : Engine.step P e.before e.decision = .next e.after e.events)
    (idle : e.before.external.current = none) : e.before.external.notifyingChild.isSome = false := by
  rcases call_cases call with ⟨a, d, cur⟩ | ⟨a, d⟩
  · rw [idle] at cur; cases cur
  · cases pending : e.before.external.notifyingChild with
    | none => rfl
    | some pid =>
      rw [d] at step
      simp [Engine.step, idle, pending] at step

theorem mem_exits {tid : Tid} {e : Edge} {st : ExitStatus} (ev : Event.exit tid.toProcessId st ∈ e.events) :
    st ∈ Exits tid e := by
  rw [exits_def]
  exact List.mem_filterMap.mpr ⟨_, ev, by simp⟩

theorem stillAlive_of_status {tid : Tid} {s : KernelState} {p : Process} {st : ExitStatus}
    (found : s.external.process? tid.toProcessId = some p) (status : p.exitStatus = some st) :
    StillAlive tid s = false := by
  rw [stillAlive_def]
  simp [found, status]

theorem stillAlive_of_gone {tid : Tid} {s : KernelState}
    (gone : (s.external.process? tid.toProcessId).isSome = false) : StillAlive tid s = false := by
  rw [stillAlive_def]
  cases h : s.external.process? tid.toProcessId with
  | none => simp [h]
  | some _ => simp [h] at gone

theorem killCall_call {tid : Tid} {e : Edge} (kill : KillCall tid e = true) :
    ∃ c, e.call = some c ∧ c.tid = pid1 ∧ c.nr = 62 ∧ c.result = some 0 := by
  rw [killCall_def] at kill
  cases h : e.call with
  | none => simp [h] at kill
  | some c =>
    simp only [h, Option.any_some, Bool.and_eq_true, beq_iff_eq] at kill
    exact ⟨c, rfl, kill.1.1.1.1, kill.1.1.1.2, kill.1.1.2⟩

/-! ### `deadlinePrefix` on appended edge lists -/

/-- The edges before the first successful kill. -/
def beforeKill (tid : Tid) (edges : List Edge) : List Edge := edges.takeWhile fun e => !KillCall tid e

/-- `deadlinePrefix` from the first successful kill on. -/
def cutRest (tid : Tid) (rest : List Edge) : Option (List Edge) := do
  let send ← rest.head?
  guard (StillAlive tid send.before)
  let untilDelivery := rest.takeWhile fun e => !DeliveredKill tid e
  let _ ← rest[untilDelivery.length]?
  guard (untilDelivery.all fun e => StillAlive tid e.after)
  return untilDelivery

theorem deadlinePrefix_split (tid : Tid) (edges : List Edge) :
    deadlinePrefix tid edges =
      (cutRest tid (edges.drop (beforeKill tid edges).length)).map (beforeKill tid edges ++ ·) := by
  unfold deadlinePrefix cutRest beforeKill
  dsimp only
  generalize (edges.takeWhile fun e => !KillCall tid e) = before
  generalize edges.drop before.length = rest
  cases h : rest.head? with
  | none => rfl
  | some send =>
    simp only [Option.bind_eq_bind, Option.bind_some]
    by_cases alive : StillAlive tid send.before = true
    · simp only [alive, guard, if_true]
      generalize rest.takeWhile (fun e => !DeliveredKill tid e) = ud
      cases h2 : rest[ud.length]? with
      | none => rfl
      | some y =>
        by_cases all : (ud.all fun e => StillAlive tid e.after) = true
        · simp [all, guard]
        · simp only [all, guard, if_false]; rfl
    · simp only [alive, guard, if_false]; rfl

theorem cutRest_some_short {tid : Tid} {rest : List Edge} (some_ : (cutRest tid rest).isSome = true) :
    (rest.takeWhile fun e => !DeliveredKill tid e).length < rest.length := by
  unfold cutRest at some_
  cases h : rest.head? with
  | none => simp [h] at some_
  | some send =>
    cases h2 : rest[(rest.takeWhile fun e => !DeliveredKill tid e).length]? with
    | none => simp [h, h2, guard] at some_
    | some y => exact (List.getElem?_eq_some_iff.mp h2).1

theorem cutRest_some_ne {tid : Tid} {rest : List Edge} (some_ : (cutRest tid rest).isSome = true) :
    rest ≠ [] := by
  rintro rfl
  simp [cutRest] at some_

/-- Edges without a successful kill in front of a list do not change whether it has a cut. -/
theorem deadlinePrefix_quiet_append {tid : Tid} {A L : List Edge} (quiet : ∀ x ∈ A, KillCall tid x = false) :
    (deadlinePrefix tid (A ++ L)).isSome = (deadlinePrefix tid L).isSome := by
  have bk : beforeKill tid (A ++ L) = A ++ beforeKill tid L :=
    takeWhile_append_of_all L (fun x mem => by simp [quiet x mem])
  rw [deadlinePrefix_split, deadlinePrefix_split, bk, List.length_append, drop_length_add_append]
  simp

theorem cutRest_append {tid : Tid} {rest : List Edge} (more : List Edge)
    (short : (rest.takeWhile fun e => !DeliveredKill tid e).length < rest.length) :
    cutRest tid (rest ++ more) = cutRest tid rest := by
  have ne : rest ≠ [] := by rintro rfl; simp at short
  unfold cutRest
  dsimp only
  rw [head?_append_of_ne_nil more ne, takeWhile_append_of_lt more short,
    List.getElem?_append_left short]

/-- A cut found on a list stays the cut of any extension. -/
theorem deadlinePrefix_extend {tid : Tid} {S1 : List Edge} (S2 : List Edge)
    (cut : (deadlinePrefix tid S1).isSome = true) : (deadlinePrefix tid (S1 ++ S2)).isSome = true := by
  rw [deadlinePrefix_split, Option.isSome_map] at cut
  have ne := cutRest_some_ne cut
  have shortB : (beforeKill tid S1).length < S1.length := by
    have : ¬ S1.length ≤ (beforeKill tid S1).length := fun le => ne (List.drop_eq_nil_iff.mpr le)
    omega
  have bk : beforeKill tid (S1 ++ S2) = beforeKill tid S1 := takeWhile_append_of_lt S2 shortB
  rw [deadlinePrefix_split, bk, drop_append_of_le S2 (Nat.le_of_lt shortB), Option.isSome_map,
    cutRest_append S2 (cutRest_some_short cut)]
  exact cut

/-- With no successful delivery possible on `S2`, a list without a cut gains none from it. -/
theorem deadlinePrefix_dead_append {tid : Tid} {S1 S2 : List Edge} (none_ : deadlinePrefix tid S1 = none)
    (dead : ∀ x ∈ S2, StillAlive tid x.before = false) : deadlinePrefix tid (S1 ++ S2) = none := by
  have delivered : ∀ x ∈ S2, (!DeliveredKill tid x) = true := by
    intro x mem; rw [deliveredKill_def]; simp [dead x mem]
  rw [deadlinePrefix_split, Option.map_eq_none_iff] at none_ ⊢
  rcases takeWhile_short_or_all (fun e => !KillCall tid e) S1 with short | all
  · have short' : (beforeKill tid S1).length < S1.length := short
    have bk : beforeKill tid (S1 ++ S2) = beforeKill tid S1 := takeWhile_append_of_lt S2 short
    rw [bk, drop_append_of_le S2 (Nat.le_of_lt short')]
    revert none_
    generalize S1.drop (beforeKill tid S1).length = rest
    intro none_
    rcases takeWhile_short_or_all (fun e => !DeliveredKill tid e) rest with shortD | allD
    · rw [cutRest_append S2 shortD]; exact none_
    · have ud : (rest ++ S2).takeWhile (fun e => !DeliveredKill tid e) = rest ++ S2 := by
        rw [takeWhile_append_of_all S2 allD, takeWhile_all delivered]
      unfold cutRest
      rw [ud]
      cases h : (rest ++ S2).head? with
      | none => rfl
      | some send =>
        simp only [Option.bind_eq_bind, Option.bind_some]
        by_cases alive : StillAlive tid send.before = true
        · simp [alive, guard]
        · simp [alive, guard]
  · have bk : beforeKill tid (S1 ++ S2) = S1 ++ beforeKill tid S2 := takeWhile_append_of_all S2 all
    rw [bk, List.length_append, drop_length_add_append]
    unfold cutRest
    cases h : (S2.drop (beforeKill tid S2).length).head? with
    | none => rfl
    | some send =>
      have mem : send ∈ S2 := List.mem_of_mem_drop (List.mem_of_mem_head? h)
      simp [dead send mem, guard]

/-- A cut begins at a successful kill on the list. -/
theorem deadlinePrefix_killCall {tid : Tid} {L : List Edge} (cut : (deadlinePrefix tid L).isSome = true) :
    ∃ x ∈ L, KillCall tid x = true := by
  rw [deadlinePrefix_split, Option.isSome_map] at cut
  unfold cutRest at cut
  cases h : (L.drop (beforeKill tid L).length).head? with
  | none => simp [h] at cut
  | some x =>
    refine ⟨x, List.mem_of_mem_drop (List.mem_of_mem_head? h), ?_⟩
    simpa using drop_takeWhile_head h

/-! ### Positions on the attempt's edges -/

theorem attemptEdges_getElem (tr : Trace) (q : Attempt) (k : Nat) :
    (attemptEdges tr q)[k]? = if q.beginAt + 1 + k ≤ q.finishAt.getD tr.edges.length then
      tr.edges[q.beginAt + 1 + k]? else none := by
  unfold attemptEdges
  rw [List.getElem?_drop, List.getElem?_take]
  by_cases h : q.beginAt + 1 + k ≤ q.finishAt.getD tr.edges.length
  · simp [h, show q.beginAt + 1 + k < q.finishAt.getD tr.edges.length + 1 by omega]
  · simp [h, show ¬ q.beginAt + 1 + k < q.finishAt.getD tr.edges.length + 1 by omega]

theorem attemptEdges_get {tr : Trace} {q : Attempt} {k : Nat} {x : Edge}
    (h : (attemptEdges tr q)[k]? = some x) :
    q.beginAt + 1 + k ≤ q.finishAt.getD tr.edges.length ∧ tr.edges[q.beginAt + 1 + k]? = some x := by
  rw [attemptEdges_getElem] at h
  split at h
  · exact ⟨by assumption, h⟩
  · cases h

theorem preExec_exec {tid : Tid} {status : PipeId} {e : Edge}
    (h : preExecObservation tid status e = some .execCommitted) : executed e tid = true := by
  cases hx : executed e tid with
  | true => rfl
  | false =>
    exfalso
    unfold preExecObservation at h
    simp only [hx, Bool.false_eq_true, ↓reduceIte, Option.bind_eq_bind] at h
    cases hc : e.call with
    | none => simp [hc] at h
    | some c =>
      simp only [hc, Option.bind_some] at h
      cases hf : e.callFile c <;> cases hr : c.result <;>
        simp [hf, hr, guard, Option.bind_eq_some_iff] at h <;> split at h <;> simp_all

/-! ### The derivation -/

/-- What the request monitor recorded about attempt `q` with child `tid` (proved from the monitor
fold in `Attempt/History.lean`): the edge of the attempt whose PID-1 kill set `q.kill`; the edge
whose `wait4(tid, _, 0, _)` returned `tid` and set `q.waited` from PID 1's memory; and the status
pipe behind `q.marker`. -/
def Recorded (tr : Trace) (q : Attempt) (tid : Tid) : Prop :=
  (∀ n, q.kill = some n → ∃ (k : Nat) (x : Edge) (c : Call), (attemptEdges tr q)[k]? = some x ∧
    x.call = some c ∧ c.tid = pid1 ∧ c.nr = 62 ∧ c.result = some n) ∧
  (∀ st, q.waited = some st → ∃ (k : Nat) (x : Edge) (c : Call) (bs : ByteArray),
    (attemptEdges tr q)[k]? = some x ∧ x.call = some c ∧ c.tid = pid1 ∧ c.nr = 61 ∧
    c.result = some (Int.ofNat tid.val) ∧ c.args.arg1 = BitVec.ofNat 64 tid.val ∧ c.args.arg3 = 0 ∧
    memory x.after pid1 c.args.arg2.toNat 4 = some bs ∧ st = UInt32.ofNat (little bs)) ∧
  (∀ m, q.marker = some m → (q.pipes[2]?).isSome = true)

/-- The kernel's wait4 reap on one accepted edge (proved in `Attempt/Wait.lean`): the reaped
process was in the table with a published status, and the word PID 1 then reads at the status
pointer reports it. -/
def WaitReapStep : Prop :=
  ∀ (e : Edge) (c : Call) (tid : Tid), Engine.step P e.before e.decision = .next e.after e.events →
    e.call = some c → c.tid = pid1 → c.nr = 61 → c.result = some (Int.ofNat tid.val) →
    1 < tid.val → tid.val < pidMaxLimit → c.args.arg1 = BitVec.ofNat 64 tid.val → c.args.arg3 = 0 →
    WaitSite e c →
    ∃ (p : Process) (es : ExitStatus), e.before.external.process? tid.toProcessId = some p ∧
      p.exitStatus = some es ∧ ∀ bs, memory e.after pid1 c.args.arg2.toNat 4 = some bs →
        StatusRange es → Reports es (UInt32.ofNat (little bs))

theorem pid1_ne {tid : Tid} (big : 1 < tid.val) : pid1 ≠ tid := by
  intro h
  have : pid1.val = 1 := rfl
  rw [h] at this
  omega

theorem reports_sigkill {core : Bool} {st : UInt32} (rep : Reports (.killed Signal.SIGKILL core) st) :
    st.toNat % 128 = Signal.SIGKILL := by
  have nine : Signal.SIGKILL = 9 := rfl
  simp only [Reports, nine] at rep ⊢
  omega

set_option maxHeartbeats 1000000 in
/-- `ChildFacts` of a forked, emitting attempt, from the three premises, the monitor's record and
the kernel's wait4 reap. -/
theorem childFacts_of {model : Model} {b : BootInput} {tr : Trace} {i : Nat} {q : Attempt} {tid : Tid}
    (boot : BootOk model gateElf b) (execution : ∃ s ds, sBoot model gateElf b = some s ∧ tr = trace s ds)
    (permitted : PermittedCalls model tr.edges)
    (exitP : ExitProvenance model) (sigP : SigkillProvenance model) (childP : ChildOutcome model)
    (reap : WaitReapStep)
    (index : (monitor model tr).attempts[i]? = some q) (emitted : q.emittedReply.isSome = true)
    (child : q.child = some tid) (waitedSome : q.waited.isSome = true) (markerSome : q.marker.isSome = true)
    (killSome : q.kill.isSome = true) (recorded : Recorded tr q tid) :
    ChildFacts tr q tid := by
  obtain ⟨s0, ds, loaded, rfl⟩ := execution
  obtain ⟨m0, hm0⟩ := Option.isSome_iff_exists.mp markerSome
  obtain ⟨killRec, waits, statusPipe⟩ := recorded
  obtain ⟨status, hstatus⟩ := Option.isSome_iff_exists.mp (statusPipe m0 hm0)
  obtain ⟨st0, hst0⟩ := Option.isSome_iff_exists.mp waitedSome
  generalize hedges : (trace s0 ds).edges = edges at permitted
  have full : BootPrefix model (trace s0 ds).edges (stateAfter s0 (trace s0 ds).edges) :=
    ⟨b, s0, ds, (trace s0 ds).edges.length, boot, loaded, by simp, rfl⟩
  obtain ⟨prior, fork, suffix, cF, split, forkCall, forkTid, forkNr, forkRes, big, small, fresh, priorQuiet,
    oneKill, life, sites, outcome⟩ := childP full (hedges ▸ permitted) i q tid status index emitted child hstatus
  change attemptEdges (trace s0 ds) q = _ at split
  -- positions
  have eFork : (attemptEdges (trace s0 ds) q)[prior.length]? = some fork := by rw [split]; simp
  have eSuf : ∀ x, (attemptEdges (trace s0 ds) q)[prior.length + 1 + x]? = suffix[x]? := by
    intro x
    rw [split, List.getElem?_append_right (by omega), show prior.length + 1 + x - prior.length = x + 1 by omega]
    rfl
  have eFS : ∀ j, (attemptEdges (trace s0 ds) q)[prior.length + j]? = (fork :: suffix)[j]? := by
    intro j
    rw [split, List.getElem?_append_right (by omega), show prior.length + j - prior.length = j by omega]
  -- a PID-1 wait4 or kill on the attempt's edges is after the fork
  have afterFork : ∀ (k : Nat) (x : Edge) (c : Call), (attemptEdges (trace s0 ds) q)[k]? = some x →
      x.call = some c → c.tid = pid1 → (c.nr = 61 ∨ c.nr = 62) → ∃ z, k = prior.length + 1 + z ∧ suffix[z]? = some x := by
    intro k x c ek call who nr
    rcases Nat.lt_trichotomy k prior.length with lt | eq | gt
    · exfalso
      rw [split, List.getElem?_append_left lt] at ek
      have := priorQuiet x (List.mem_of_getElem? ek) c call who
      omega
    · exfalso
      subst eq
      rw [eFork] at ek; cases ek
      rw [forkCall] at call; cases call
      omega
    · refine ⟨k - prior.length - 1, by omega, ?_⟩
      rw [← eSuf, show prior.length + 1 + (k - prior.length - 1) = k by omega]
      exact ek
  obtain ⟨forkLe, absFork⟩ := attemptEdges_get eFork
  rw [hedges] at forkLe absFork
  -- the edges of the attempt before the child's fork carry no successful kill
  have quietPF : ∀ y ∈ prior ++ [fork], KillCall tid y = false := by
    intro y mem
    cases hk : KillCall tid y with
    | false => rfl
    | true =>
      exfalso
      obtain ⟨c, call, who, nr, _⟩ := killCall_call hk
      rcases List.mem_append.mp mem with inPrior | isFork
      · exact (priorQuiet y inPrior c call who).2 nr
      · obtain rfl := List.mem_singleton.mp isFork
        rw [forkCall] at call
        cases call
        rw [forkNr] at nr
        cases nr
  -- the reaping wait, and the exit it reports
  have analysis : ∀ st, q.waited = some st → ∃ (w : Nat) (ew : Edge) (pr : Process) (es : ExitStatus)
      (x : Nat) (ex : Edge), suffix[w]? = some ew ∧ Reaps tid ew ∧
      ew.before.external.process? tid.toProcessId = some pr ∧ pr.exitStatus = some es ∧
      Reports es st ∧ x < w ∧ suffix[x]? = some ex ∧ Event.exit tid.toProcessId es ∈ ex.events ∧
      ChildEdge tid ex = true ∧
      ((∃ core, es = .killed Signal.SIGKILL core) ↔ (deadlinePrefix tid (suffix.take w)).isSome = true) ∧
      ∀ y ∈ suffix.drop w, StillAlive tid y.before = false := by
    intro st waited
    obtain ⟨k', ew, cw, bs, ek', callW, tidW, nrW, resW, arg1W, arg3W, memW, stEq⟩ := waits st waited
    obtain ⟨w, rfl, sw⟩ := afterFork k' ew cw ek' callW tidW (.inl nrW)
    obtain ⟨leW, absW⟩ := attemptEdges_get ek'
    rw [hedges] at leW absW
    have stepW := trace_step (s := s0) (ds := ds) (hedges ▸ List.mem_of_getElem? absW)
    have site := sites ew (List.mem_of_getElem? sw) cw callW tidW nrW
    obtain ⟨pr, es, procW, statusW, repW⟩ :=
      reap ew cw tid stepW callW tidW nrW resW big small arg1W arg3W site
    have reapsW : Reaps tid ew := ⟨cw, callW, tidW, nrW, resW⟩
    -- the prefix before the wait
    generalize hW : q.beginAt + 1 + (prior.length + 1 + w) = W at leW absW
    have beforeW : ew.before = stateAfter s0 (edges.take W) := by
      rw [← hedges]; exact trace_before (hedges ▸ absW)
    have prefixBoot : BootPrefix model (edges.take W) ew.before :=
      ⟨b, s0, ds, W, boot, loaded, by rw [hedges], beforeW⟩
    have prefixPermitted : PermittedCalls model (edges.take W) :=
      fun e mem => permitted e (List.mem_of_mem_take mem)
    obtain ⟨range, prov⟩ := exitP prefixBoot prefixPermitted tid pr es procW statusW
    have rep : Reports es st := stEq ▸ repW bs memW range
    -- chain within the attempt's edges
    have chainAt : ∀ {j : Nat} {y y' : Edge}, edges[j]? = some y → edges[j + 1]? = some y' →
        y'.before = y.after := by
      intro j y y' hy hy'
      exact trace_chain (s := s0) (ds := ds) (hedges ▸ hy) (hedges ▸ hy')
    have absFS : ∀ j y, j ≤ w + 1 → (fork :: suffix)[j]? = some y →
        edges[q.beginAt + 1 + prior.length + j]? = some y := by
      intro j y jw hy
      rw [← eFS, attemptEdges_getElem, hedges, if_pos (by omega), show q.beginAt + 1 + (prior.length + j) =
        q.beginAt + 1 + prior.length + j by omega] at hy
      exact hy
    -- no reap before the recorded one
    have noReap : ∀ (i : Nat) (y : Edge), i ≤ w → (fork :: suffix)[i]? = some y → ¬Reaps tid y := by
      intro i y iw hy reaps
      obtain ⟨prev, hprev⟩ : ∃ e, (fork :: suffix)[w]? = some e := by
        cases w with
        | zero => exact ⟨fork, rfl⟩
        | succ w' =>
          obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp
            (show (suffix[w']?).isSome = true by
              have : w' < suffix.length := by
                have := (List.getElem?_eq_some_iff.mp sw).1; omega
              simp [this])
          exact ⟨e, by simpa using he⟩
      have afterSome : (prev.after.external.process? tid.toProcessId).isSome = true := by
        have a1 := absFS w prev (by omega) hprev
        have a2 : edges[q.beginAt + 1 + prior.length + w + 1]? = some ew := by
          rw [← hW] at absW; rw [← absW]; congr 1; omega
        rw [← chainAt a1 a2, procW]; rfl
      exact ((life w prev hprev).mp afterSome) i y iw hy reaps
    rcases prov with ⟨idle, pending⟩ | ⟨kx, ex, ekx, exitEv, childE, cont⟩
    · have := call_not_pending callW stepW idle
      simp [pending] at this
    rw [List.getElem?_take] at ekx
    split at ekx
    case isFalse => cases ekx
    rename_i kxW
    -- the exit edge lies after the fork
    have forkLt : q.beginAt + 1 + prior.length < kx := by
      rcases Nat.lt_or_ge (q.beginAt + 1 + prior.length) kx with lt | ge
      · exact lt
      rcases Nat.lt_or_eq_of_le ge with lt | eq
      · exfalso
        obtain ⟨prevF, hprevF⟩ : ∃ e, edges[q.beginAt + prior.length]? = some e :=
          Option.isSome_iff_exists.mp (by
            have := (List.getElem?_eq_some_iff.mp absFork).1
            simp [show q.beginAt + prior.length < edges.length by omega])
        have alive := cont (q.beginAt + prior.length) prevF (by omega)
          (by rw [List.getElem?_take, if_pos (by omega)]; exact hprevF)
        have chain := chainAt hprevF (show edges[q.beginAt + prior.length + 1]? = some fork by
          rw [← absFork]; congr 1; omega)
        rw [← chain, fresh] at alive
        cases alive
      · exfalso
        subst eq
        rw [absFork] at ekx
        cases ekx
        rw [childEdge_of_call forkCall (by rw [forkTid]; exact pid1_ne big)] at childE
        cases childE
    obtain ⟨x, rfl⟩ : ∃ x, kx = q.beginAt + 1 + prior.length + 1 + x :=
      ⟨kx - (q.beginAt + 1 + prior.length) - 1, by omega⟩
    have sx : suffix[x]? = some ex := by
      rw [← eSuf, attemptEdges_getElem, hedges, if_pos (by omega)]
      rw [← ekx]; congr 1; omega
    -- the child is in the table from the fork until the wait
    have cont' : ∀ (j : Nat) (y : Edge), q.beginAt + 1 + prior.length ≤ j → (edges.take W)[j]? = some y →
        (y.after.external.process? tid.toProcessId).isSome = true := by
      intro j y fj hy
      rw [List.getElem?_take] at hy
      split at hy
      case isFalse => cases hy
      rename_i jW
      have pos : (fork :: suffix)[j - (q.beginAt + 1 + prior.length)]? = some y := by
        rw [← eFS, attemptEdges_getElem, hedges, if_pos (by omega)]
        rw [← hy]; congr 1; omega
      exact (life _ y pos).mpr (fun i' y' le hy' => noReap i' y' (by omega) hy')
    have absForkTake : (edges.take W)[q.beginAt + 1 + prior.length]? = some fork := by
      rw [List.getElem?_take, if_pos (by omega)]; exact absFork
    have dropEq : (edges.take W).drop (q.beginAt + 1 + prior.length + 1) = suffix.take w := by
      apply List.ext_getElem?
      intro n
      rw [List.getElem?_drop, List.getElem?_take, List.getElem?_take, ← eSuf, attemptEdges_getElem, hedges]
      by_cases nw : n < w
      · rw [if_pos (by omega), if_pos nw, if_pos (by omega)]
        congr 1; omega
      · rw [if_neg (by omega), if_neg nw]
    have sig := sigP prefixBoot prefixPermitted _ fork cF tid absForkTake forkCall forkTid forkNr forkRes
      cont' pr es procW statusW
    rw [dropEq] at sig
    -- after the reap the child is gone
    have dead : ∀ y ∈ suffix.drop w, StillAlive tid y.before = false := by
      intro y mem
      obtain ⟨z, hz⟩ := List.mem_iff_getElem?.mp mem
      rw [List.getElem?_drop] at hz
      cases z with
      | zero =>
        rw [Nat.add_zero, sw] at hz
        cases hz
        exact stillAlive_of_status procW statusW
      | succ z =>
        obtain ⟨prev, hprev⟩ : ∃ e, suffix[w + z]? = some e := Option.isSome_iff_exists.mp (by
          have := (List.getElem?_eq_some_iff.mp hz).1
          simp [show w + z < suffix.length by omega])
        have lt : w + z < suffix.length := (List.getElem?_eq_some_iff.mp hprev).1
        have inAttempt : q.beginAt + 1 + (prior.length + 1 + (w + z + 1)) ≤
            (q.finishAt.getD (trace s0 ds).edges.length) := by
          have := (attemptEdges_get (show (attemptEdges (trace s0 ds) q)[prior.length + 1 + (w + (z + 1))]? = some y by
            rw [eSuf]; exact hz)).1
          omega
        have a1 : edges[q.beginAt + 1 + prior.length + 1 + (w + z)]? = some prev := by
          have := attemptEdges_get (show (attemptEdges (trace s0 ds) q)[prior.length + 1 + (w + z)]? = some prev by
            rw [eSuf]; exact hprev)
          rw [hedges] at this; rw [← this.2]; congr 1; omega
        have a2 : edges[q.beginAt + 1 + prior.length + 1 + (w + z) + 1]? = some y := by
          have := attemptEdges_get (show (attemptEdges (trace s0 ds) q)[prior.length + 1 + (w + (z + 1))]? = some y by
            rw [eSuf]; exact hz)
          rw [hedges] at this; rw [← this.2]; congr 1; omega
        rw [chainAt a1 a2]
        apply stillAlive_of_gone
        have posPrev : (fork :: suffix)[w + z + 1]? = some prev := by simpa using hprev
        cases h : (prev.after.external.process? tid.toProcessId).isSome with
        | false => rfl
        | true =>
          exact absurd reapsW ((life _ prev posPrev).mp h (w + 1) ew (by omega) (by simpa using sw))
    exact ⟨w, ew, pr, es, x, ex, sw, reapsW, procW, statusW, rep, by omega, sx, exitEv, childE, sig, dead⟩
  -- exits before the child's first decisive outcome are the gate's SIGKILL
  have exitsKilled : ¬LoaderDeathFor (trace s0 ds) q → q.marker = some .empty →
      ∀ (z : Nat) (ey : Edge) (σ : ExitStatus), suffix[z]? = some ey → Event.exit tid.toProcessId σ ∈ ey.events →
        (∃ core, σ = .killed Signal.SIGKILL core) ∨ ∃ j < z, ∃ y, suffix[j]? = some y ∧ executed y tid = true := by
    intro survived marker z ey σ hz ev
    have lift : ∀ {L : List Edge}, KilledOrLoader ⟨(trace s0 ds).edges, none⟩ q tid L → ey ∈ L →
        ∃ core, σ = .killed Signal.SIGKILL core := by
      intro L kl mem
      rcases kl ey mem σ ev with k | ld
      · exact k
      · exact absurd ld survived
    cases hfo : firstPreExecOutcome tid status suffix with
    | none =>
      rw [hfo] at outcome
      exact .inl (lift outcome (List.mem_of_getElem? hz))
    | some o =>
      rw [hfo] at outcome
      obtain ⟨earlier, edge, later, sufEq, obs, _, early, rest⟩ := outcome
      subst sufEq
      have assoc : earlier ++ edge :: later = (earlier ++ [edge]) ++ later := by simp
      rw [assoc] at hz
      by_cases ze : z < (earlier ++ [edge]).length
      · rw [List.getElem?_append_left ze] at hz
        exact .inl (lift early (List.mem_of_getElem? hz))
      · rw [List.getElem?_append_right (by omega)] at hz
        cases o with
        | execCommitted =>
          refine .inr ⟨earlier.length, by simp at ze; omega, edge, by simp, preExec_exec obs⟩
        | markerWritten => exact absurd marker rest
        | reporterBlocked => exact .inl (lift rest (List.mem_of_getElem? hz))
  have cutE : ∀ w, (deadlinePrefix tid (attemptEdges (trace s0 ds) q)).isSome =
      (deadlinePrefix tid (suffix.take w ++ suffix.drop w)).isSome := by
    intro w
    rw [split, List.take_append_drop, show prior ++ fork :: suffix = (prior ++ [fork]) ++ suffix by simp]
    exact deadlinePrefix_quiet_append quietPF
  refine ⟨?started, ?reaped, ?killed, ?natural⟩
  case reaped =>
    intro st waited
    obtain ⟨w, ew, pr, es, x, ex, sw, _, _, _, rep, _, sx, ev, childE, _, _⟩ := analysis st waited
    exact ⟨prior.length + 1 + x, ex, es, by rw [eSuf]; exact sx, childE, mem_exits ev, rep⟩
  case killed =>
    intro st waited sk
    obtain ⟨w, ew, pr, es, x, ex, sw, _, _, _, rep, _, sx, ev, childE, sig, _⟩ := analysis st waited
    obtain ⟨core, hes⟩ := decode_killed rep (by rw [sk]; decide)
    rw [sk] at hes
    have cut1 := sig.mp ⟨core, hes⟩
    refine ⟨?_, by rw [cutE w]; exact deadlinePrefix_extend _ cut1⟩
    obtain ⟨y, mem, hk⟩ := deadlinePrefix_killCall cut1
    obtain ⟨c, call, who, nr, res⟩ := killCall_call hk
    obtain ⟨z, hz⟩ := List.mem_iff_getElem?.mp (List.mem_of_mem_take mem)
    obtain ⟨n, kn⟩ := Option.isSome_iff_exists.mp killSome
    obtain ⟨k, x, c', ek, call', who', nr', res'⟩ := killRec n kn
    obtain ⟨z', rfl, hz'⟩ := afterFork k x c' ek call' who' (.inr nr')
    obtain rfl := oneKill z' z x y c' c n 0 hz' hz call' call who' who nr' nr res' res
    rw [hz] at hz'; cases hz'
    rw [call] at call'; cases call'
    rw [res] at res'; cases res'
    exact kn
  case natural =>
    intro st waited nk marker survived
    obtain ⟨w, ew, pr, es, x, ex, sw, _, _, _, rep, xw, sx, ev, childE, sig, dead⟩ := analysis st waited
    have notKilled : ¬∃ core, es = .killed Signal.SIGKILL core := by
      rintro ⟨core, rfl⟩
      exact nk (reports_sigkill rep)
    have cut1 : deadlinePrefix tid (suffix.take w) = none := by
      cases h : deadlinePrefix tid (suffix.take w) with
      | none => rfl
      | some _ => exact absurd (sig.mpr (by simp [h])) notKilled
    refine ⟨?_, prior.length + 1 + x, ex, es, by rw [eSuf]; exact sx, childE, mem_exits ev, rep, ?_⟩
    · have := cutE w
      rw [deadlinePrefix_dead_append cut1 dead] at this
      cases h : deadlinePrefix tid (attemptEdges (trace s0 ds) q) with
      | none => rfl
      | some _ => simp [h] at this
    · rcases exitsKilled survived marker x ex es sx ev with k | ⟨j, jx, y, hy, exec⟩
      · exact absurd k notKilled
      · exact ⟨prior.length + 1 + j, by omega, y, by rw [eSuf]; exact hy, exec⟩
  case started =>
    intro marker survived
    obtain ⟨w, ew, pr, es, x, ex, sw, _, _, _, rep, xw, sx, ev, childE, sig, dead⟩ := analysis st0 hst0
    rcases exitsKilled survived marker x ex es sx ev with k | ⟨j, jx, y, hy, exec⟩
    · left
      rw [cutE w]
      exact deadlinePrefix_extend _ (sig.mp k)
    · right
      exact ⟨y, by rw [split]; simp [List.mem_of_getElem? hy], exec⟩

end ProvableZdr.Gate.Contracts.Attempt
