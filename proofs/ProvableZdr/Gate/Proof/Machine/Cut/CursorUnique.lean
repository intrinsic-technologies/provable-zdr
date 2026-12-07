import ProvableZdr.Gate.Proof.Invariant

/-! The cursor of an invariant is a function of the history: the tail is fixed by
`TailSource` (the session byte stream only grows along prefixes) and the reservation
state `(ready, next)` by the nonce schedule of the planned frames (`Ledger.budget`). -/

namespace ProvableZdr.Gate.Proof.Cut
open Spec Spec.Gate LinuxUser

theorem nonceSchedule_nil {b : Bool} {i : Nat} (s : NonceSchedule [] b i) : b = false ∧ i = 0 := by
  generalize e : ([] : List ByteArray) = ns at s
  cases s with
  | empty => exact ⟨rfl, rfl⟩
  | ready => cases e
  | reply _ _ => simp at e

theorem nonceSchedule_single {x : ByteArray} {b : Bool} {i : Nat} (s : NonceSchedule [x] b i) :
    b = true ∧ i = 0 := by
  generalize e : [x] = ns at s
  cases s with
  | empty => cases e
  | ready => exact ⟨rfl, rfl⟩
  | @reply ns j prior _ =>
    have : ns = [] := by
      cases ns with
      | nil => rfl
      | cons a t => simp at e
    subst this
    exact absurd (nonceSchedule_nil prior).1 (by simp)

theorem nonceSchedule_snoc {ns : List ByteArray} {x : ByteArray} {b : Bool} {i : Nat}
    (s : NonceSchedule (ns ++ [x]) b i) (ne : ns ≠ []) :
    ∃ j, b = true ∧ i = j + 1 ∧ NonceSchedule ns true j := by
  generalize e : ns ++ [x] = all at s
  cases s with
  | empty => simp at e
  | ready =>
    have : ns = [] := by
      cases ns with
      | nil => rfl
      | cons a t => simp at e
    exact (ne this).elim
  | @reply ns' j prior _ =>
    have := (List.append_inj' e rfl).1
    subst this
    exact ⟨j, rfl, rfl, prior⟩

theorem nonceSchedule_unique {ns : List ByteArray} {b b' : Bool} {i i' : Nat}
    (s : NonceSchedule ns b i) (s' : NonceSchedule ns b' i') : b = b' ∧ i = i' := by
  induction s generalizing b' i' with
  | empty =>
    obtain ⟨rfl, rfl⟩ := nonceSchedule_nil s'
    exact ⟨rfl, rfl⟩
  | ready =>
    obtain ⟨rfl, rfl⟩ := nonceSchedule_single s'
    exact ⟨rfl, rfl⟩
  | @reply ns j prior _ ih =>
    by_cases empty : ns = []
    · subst empty
      exact absurd (nonceSchedule_nil prior).1 (by simp)
    · obtain ⟨j', rfl, rfl, p'⟩ := nonceSchedule_snoc s' empty
      obtain ⟨_, rfl⟩ := ih p'
      exact ⟨rfl, rfl⟩

private theorem session_step_mono (s : Channels) (op : Option Tid × SocketOp) :
    s.session.size ≤ (let invalid := {s with valid := false}
      match op.2 with
      | .connect id cid port toHost =>
        if op.1 != some pid1 || cid != 3 || toHost || (s.active.lookup id).isSome then invalid else
        {s with active := (id, port) :: s.active, connects := s.connects ++ [port]}
      | .stream id bs =>
        if op.1 != some pid1 then invalid else match s.active.lookup id with
        | some 9000 => {s with heartbeat := s.heartbeat ++ bs}
        | some 5000 => {s with session := s.session ++ bs}
        | _ => invalid
      | .close id =>
        if op.1 == some pid1 && (s.active.lookup id).isSome then
          {s with active := s.active.filter fun p => p.1 != id} else invalid
      | .shutdown _ | .other => invalid).session.size := by
  cases op.2 with
  | connect id cid port toHost =>
    dsimp only; split <;> exact Nat.le_refl _
  | stream id bs =>
    dsimp only
    split
    · exact Nat.le_refl _
    · cases s.active.lookup id with
      | none => exact Nat.le_refl _
      | some port => split <;> simp [ByteArray.size_append]
  | close id =>
    dsimp only; split <;> exact Nat.le_refl _
  | shutdown _ => exact Nat.le_refl _
  | other => exact Nat.le_refl _

private theorem session_foldl_mono (s : Channels) (ops : List (Option Tid × SocketOp)) :
    s.session.size ≤ (ops.foldl (fun s (t, op) =>
      let invalid := {s with valid := false}
      match op with
      | .connect id cid port toHost =>
        if t != some pid1 || cid != 3 || toHost || (s.active.lookup id).isSome then invalid else
        {s with active := (id, port) :: s.active, connects := s.connects ++ [port]}
      | .stream id bs =>
        if t != some pid1 then invalid else match s.active.lookup id with
        | some 9000 => {s with heartbeat := s.heartbeat ++ bs}
        | some 5000 => {s with session := s.session ++ bs}
        | _ => invalid
      | .close id =>
        if t == some pid1 && (s.active.lookup id).isSome then
          {s with active := s.active.filter fun p => p.1 != id} else invalid
      | .shutdown _ | .other => invalid) s).session.size := by
  induction ops generalizing s with
  | nil => exact Nat.le_refl _
  | cons op rest ih =>
    rw [List.foldl_cons]
    exact Nat.le_trans (session_step_mono s op) (ih _)

/-- Copy of `ReadFrameMonitor.rawAt_mono` (private there). -/
theorem rawAt_mono (pre post : List Edge) :
    (rawAt installed pre).size ≤ (rawAt installed (pre ++ post)).size := by
  unfold rawAt channels vsockOut history
  rw [List.flatMap_append, List.foldl_append]
  exact session_foldl_mono _ _

theorem rawAt_mono_prefix {a b : List Edge} (p : a <+: b) :
    (rawAt installed a).size ≤ (rawAt installed b).size := by
  obtain ⟨t, rfl⟩ := p
  exact rawAt_mono a t

/-- The tail witness of a history is unique. -/
theorem tailSource_unique {h : List Edge} {t t' : Option Frame}
    (src : TailSource installed h t) (src' : TailSource installed h t') : t = t' := by
  unfold TailSource at src src'
  cases t with
  | none =>
    cases t' with
    | none => rfl
    | some f' => exact absurd src'.1 (by omega)
  | some f =>
    cases t' with
    | none => exact absurd src.1 (by omega)
    | some f' =>
      obtain ⟨_, pre, e, post, next, split, lo, hi, phase⟩ := src
      obtain ⟨_, pre', e', post', next', split', lo', hi', phase'⟩ := src'
      have pa : pre ++ [e] <+: h := ⟨post, by simp [split]⟩
      have pb : pre' ++ [e'] <+: h := ⟨post', by simp [split']⟩
      have qa : pre <+: h := ⟨e :: post, split.symm⟩
      have qb : pre' <+: h := ⟨e' :: post', split'.symm⟩
      have same : pre.length = pre'.length := by
        rcases Nat.lt_trichotomy pre.length pre'.length with lt | eq | gt
        · have le : (pre ++ [e]).length ≤ pre'.length := by simp; omega
          have := rawAt_mono_prefix (List.prefix_of_prefix_length_le pa qb le)
          omega
        · exact eq
        · have le : (pre' ++ [e']).length ≤ pre.length := by simp; omega
          have := rawAt_mono_prefix (List.prefix_of_prefix_length_le pb qa le)
          omega
      have eqp : pre = pre' :=
        (List.prefix_of_prefix_length_le qa qb (Nat.le_of_eq same)).eq_of_length same
      subst eqp
      rw [phase] at phase'
      cases phase'
      rfl

/-- A tail witness survives a suffix that changes neither the complete frames nor the raw
session bytes. -/
theorem tailSource_suffix {pre suf : List Edge} {t : Option Frame}
    (src : TailSource installed pre t)
    (frames : framesAt installed (pre ++ suf) = framesAt installed pre)
    (raw : rawAt installed (pre ++ suf) = rawAt installed pre) :
    TailSource installed (pre ++ suf) t := by
  unfold TailSource at *
  rw [frames, raw]
  cases t with
  | none => exact src
  | some f =>
    obtain ⟨lt, a, e, b, next, split, lo, hi, phase⟩ := src
    exact ⟨lt, a, e, b ++ suf, next, by simp [split], lo, hi, phase⟩

/-- The cursor of an earlier prefix is the current cursor when the intervening edges
change neither the complete frames nor the raw session bytes. -/
theorem cursor_of_suffix {pre suf : List Edge} {s0 s : KernelState} {w0 w : Cursor}
    (old : Invariant installed pre s0 w0) (inv : Invariant installed (pre ++ suf) s w)
    (frames : framesAt installed (pre ++ suf) = framesAt installed pre)
    (raw : rawAt installed (pre ++ suf) = rawAt installed pre) : w = w0 := by
  have tail := tailSource_unique inv.endpoint.tail (tailSource_suffix old.endpoint.tail frames raw)
  have b := inv.ledger.budget
  have b0 := old.ledger.budget
  rw [planned, tail, frames] at b
  rw [planned] at b0
  obtain ⟨r, n⟩ := nonceSchedule_unique b b0
  cases w; cases w0
  simp_all

end ProvableZdr.Gate.Proof.Cut
