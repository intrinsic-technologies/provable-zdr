import ProvableZdr.Gate.Contracts.Attempt.History

/-! # Where the monitor's marker and output come from, after the reap

`Witnessed` (`Contracts/Attempt/History.lean`) places the marker read after some PID-1 wait4 call
of the attempt. `MonReads` strengthens it and adds the output: the marker and each nonempty output
were read by PID 1 from the attempt's status pipe (`pipes[2]`) and output pipe (`pipes[1]`) at an
edge of the attempt after a PID-1 wait4 that returned (`ReapBefore`). The monitor records either
only once `q.waited` is set, and `Witnessed.waited` names the edge that set it, a wait4 with a
result. It holds of every attempt of the monitor on every trace (`reads_monitor`), by the
traversal of `RecE.observe`. -/

namespace ProvableZdr.Gate.Proof.KfSigkill
open Spec Spec.Gate LinuxUser LinuxUserPrelude
open Contracts.Attempt

set_option quotPrecheck false
local notation "ModifyAttempt" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.modifyAttempt
local notation "Feed" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.feed
local notation "RequestStep" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.requestStep
local notation "FileStep" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.fileStep

/-- A PID-1 wait4 that returned, strictly between the attempt's begin and position `j`. -/
def ReapBefore (edges : List Edge) (start j : Nat) : Prop :=
  ∃ (W : Nat) (x : Edge) (c : Call) (n : Int), start < W ∧ W < j ∧ edges[W]? = some x ∧
    x.call = some c ∧ c.tid = pid1 ∧ c.nr = 61 ∧ c.result = some n

/-- PID 1's read on edge `e` of the attempt's pipe `k`, returning `bytes`. -/
def PipeRead (q : Attempt) (k : Nat) (e : Edge) (bytes : ByteArray) : Prop :=
  ∃ id, q.pipes[k]? = some id ∧ MarkerRead e id bytes

/-- The marker and the output of `q` and the reads they were taken from. -/
structure MonReads (edges : List Edge) (pos : Nat) (q : Attempt) : Prop where
  marker : ∀ m, q.marker = some m → ∃ (j : Nat) (e : Edge), q.beginAt < j ∧ j ≤ pos ∧
    (∀ f, q.finishAt = some f → j ≤ f) ∧ edges[j]? = some e ∧ ReapBefore edges q.beginAt j ∧
    PipeRead q 2 e m
  output : q.output.size ≠ 0 → ∃ (j : Nat) (e : Edge) (bytes : ByteArray), q.beginAt < j ∧ j ≤ pos ∧
    (∀ f, q.finishAt = some f → j ≤ f) ∧ edges[j]? = some e ∧ ReapBefore edges q.beginAt j ∧
    PipeRead q 1 e bytes ∧ bytes.size ≠ 0

namespace MonReads
variable {edges : List Edge} {pos : Nat} {q : Attempt}

theorem of_eq {q' : Attempt} (h : MonReads edges pos q) (b : q'.beginAt = q.beginAt)
    (f : q'.finishAt = q.finishAt) (p : q'.pipes = q.pipes) (m : q'.marker = q.marker)
    (o : q'.output = q.output) : MonReads edges pos q' := by
  obtain ⟨hm, ho⟩ := h
  refine ⟨?_, ?_⟩
  · intro mm set
    rw [m] at set
    obtain ⟨j, e, lo, hi, fin, at_, reap, id, pipe, read⟩ := hm mm set
    exact ⟨j, e, b ▸ lo, hi, f ▸ fin, at_, b ▸ reap, id, p ▸ pipe, read⟩
  · intro size
    rw [o] at size
    obtain ⟨j, e, bs, lo, hi, fin, at_, reap, ⟨id, pipe, read⟩, nz⟩ := ho size
    exact ⟨j, e, bs, b ▸ lo, hi, f ▸ fin, at_, b ▸ reap, ⟨id, p ▸ pipe, read⟩, nz⟩

theorem mono {pos' : Nat} (h : MonReads edges pos q) (le : pos ≤ pos') : MonReads edges pos' q := by
  obtain ⟨hm, ho⟩ := h
  refine ⟨?_, ?_⟩
  · intro m set
    obtain ⟨j, e, lo, hi, rest⟩ := hm m set
    exact ⟨j, e, lo, Nat.le_trans hi le, rest⟩
  · intro size
    obtain ⟨j, e, bs, lo, hi, rest⟩ := ho size
    exact ⟨j, e, bs, lo, Nat.le_trans hi le, rest⟩

theorem fresh (edges : List Edge) (pos : Nat) : MonReads edges pos ({beginAt := pos} : Attempt) :=
  ⟨by simp, fun size => (size rfl).elim⟩

theorem finished (h : MonReads edges pos q) : MonReads edges pos {q with finishAt := some pos} := by
  obtain ⟨hm, ho⟩ := h
  refine ⟨?_, ?_⟩
  · intro m set
    obtain ⟨j, e, lo, hi, _, rest⟩ := hm m set
    exact ⟨j, e, lo, hi, fun f eq => by simp at eq; omega, rest⟩
  · intro size
    obtain ⟨j, e, bs, lo, hi, _, rest⟩ := ho size
    exact ⟨j, e, bs, lo, hi, fun f eq => by simp at eq; omega, rest⟩

theorem pipes_push (h : MonReads edges pos q) (id : PipeId) :
    MonReads edges pos {q with pipes := q.pipes.push id} := by
  have keep : ∀ {k : Nat} {x : PipeId}, q.pipes[k]? = some x → (q.pipes.push id)[k]? = some x := by
    intro k x pipe
    have lt := (Array.getElem?_eq_some_iff.mp pipe).1
    simpa [Array.getElem?_push, show k ≠ q.pipes.size by omega] using pipe
  obtain ⟨hm, ho⟩ := h
  refine ⟨?_, ?_⟩
  · intro m set
    obtain ⟨j, e, lo, hi, fin, at_, reap, x, pipe, read⟩ := hm m set
    exact ⟨j, e, lo, hi, fin, at_, reap, x, keep pipe, read⟩
  · intro size
    obtain ⟨j, e, bs, lo, hi, fin, at_, reap, ⟨x, pipe, read⟩, nz⟩ := ho size
    exact ⟨j, e, bs, lo, hi, fin, at_, reap, ⟨x, keep pipe, read⟩, nz⟩

/-- The reap that set `q.waited` precedes a read on the current edge. -/
theorem reap_of_waited {st : UInt32} (w : Witnessed edges pos q) (waited : q.waited = some st)
    {e : Edge} {id : PipeId} {bytes : ByteArray} (cur : edges[pos]? = some e)
    (read : MarkerRead e id bytes) : ReapBefore edges q.beginAt pos := by
  obtain ⟨W, x, c', _, _, lo, hi, _, at_, called, who, nr', _, res, _⟩ := w.waited st waited
  obtain ⟨c, _, call, _, nr, _⟩ := read
  have lt : W < pos := by
    apply Nat.lt_of_le_of_ne hi
    rintro rfl
    obtain rfl := Option.some.inj (at_.symm.trans cur)
    obtain rfl := Option.some.inj (called.symm.trans call)
    omega
  exact ⟨W, x, c', _, lo, lt, at_, called, who, nr', res⟩

theorem marker_set (h : MonReads edges pos q) (w : Witnessed edges pos q) {bytes id e st}
    (pipe : q.pipes[2]? = some id) (waited : q.waited = some st) (open_ : q.finishAt = none)
    (cur : edges[pos]? = some e) (read : MarkerRead e id bytes) :
    MonReads edges pos {q with marker := some bytes} := by
  have reap := reap_of_waited (q := q) w waited cur read
  have lo : q.beginAt < pos := by
    obtain ⟨W, _, _, _, l, h', _⟩ := reap
    omega
  refine ⟨?_, h.output⟩
  intro m set
  obtain rfl := Option.some.inj set
  exact ⟨pos, e, lo, Nat.le_refl _, by simp [open_], cur, reap, id, pipe, read⟩

theorem output_set (h : MonReads edges pos q) (w : Witnessed edges pos q) {bytes id st} {e : Edge}
    {c : Call} {n : Int}
    (pipe : q.pipes[1]? = some id) (waited : q.waited = some st) (open_ : q.finishAt = none)
    (cur : edges[pos]? = some e) (read : MarkerRead e id bytes) (call : e.call = some c)
    (res : c.result = some n) (positive : n > 0) :
    MonReads edges pos {q with output := q.output ++ bytes} := by
  have reap := reap_of_waited (q := q) w waited cur read
  have lo : q.beginAt < pos := by
    obtain ⟨W, _, _, _, l, h', _⟩ := reap
    omega
  have nz : bytes.size ≠ 0 := by
    obtain ⟨c', _, call', _, _, _, _, _, ret⟩ := read
    obtain rfl := Option.some.inj (call.symm.trans call')
    have count := returned_count ret
    intro zero
    rw [zero, res] at count
    cases count
    simp at positive
  refine ⟨h.marker, ?_⟩
  intro _
  exact ⟨pos, e, bytes, lo, Nat.le_refl _, by simp [open_], cur, reap, ⟨id, pipe, read⟩, nz⟩

end MonReads

/-- The monitor invariant while observing the edge `e` at position `p`, with the reads. -/
structure OutE (edges : List Edge) (e : Edge) (p : Nat) (a : Monitor) : Prop where
  recE : RecE edges e p a
  out : ∀ (i : Nat) (q : Attempt), a.attempts[i]? = some q → MonReads edges p q

namespace OutE
variable {edges : List Edge} {e : Edge} {p : Nat} {a : Monitor}

theorem congr {b : Monitor} (h : OutE edges e p a) (attempts : b.attempts = a.attempts)
    (active : b.active = a.active) (pos : b.pos = a.pos) : OutE edges e p b := by
  refine ⟨h.recE.congr attempts active pos, ?_⟩
  intro i q found; rw [attempts] at found; exact h.out i q found

theorem modify_at {f : Attempt → Attempt} {i : Nat} {q : Attempt} (h : OutE edges e p a)
    (act : a.active = some i) (found : a.attempts[i]? = some q)
    (w : Witnessed edges p (f q) ∧ MonReads edges p (f q)) (fin : (f q).finishAt = q.finishAt) :
    OutE edges e p (ModifyAttempt a f) := by
  refine ⟨h.recE.modify_at act found w.1 fin, ?_⟩
  intro j q' found'
  rw [modifyAttempt_get] at found'
  split at found'
  · rename_i actj
    rw [act] at actj; cases actj
    rw [found] at found'
    cases found'
    exact w.2
  · exact h.out j q' found'

theorem modify_gen (h : OutE edges e p a) (f : Attempt → Attempt)
    (w : ∀ q, Witnessed edges p q → Witnessed edges p (f q))
    (r : ∀ q, MonReads edges p q → MonReads edges p (f q))
    (fin : ∀ q, (f q).finishAt = q.finishAt) :
    OutE edges e p (ModifyAttempt a f) := by
  refine ⟨h.recE.modify_gen f w fin, ?_⟩
  intro j q' found'
  rw [modifyAttempt_get] at found'
  split at found'
  · obtain ⟨q, found, rfl⟩ := Option.map_eq_some_iff.mp found'
    exact r q (h.out j q found)
  · exact h.out j q' found'

theorem finish_gen {b : Monitor} (h : OutE edges e p b) (b' : Monitor)
    (att : b'.attempts = (ModifyAttempt b (fun q => {q with finishAt := some b.pos})).attempts)
    (act : b'.active = none) (pos : b'.pos = b.pos) : OutE edges e p b' := by
  refine ⟨h.recE.finish_gen b' att act pos, ?_⟩
  intro j q' found'
  rw [att, modifyAttempt_get] at found'
  split at found'
  · obtain ⟨q, found, rfl⟩ := Option.map_eq_some_iff.mp found'
    rw [h.recE.pos_eq]
    exact (h.out j q found).finished
  · exact h.out j q' found'

theorem push_gen (h : OutE edges e p a) (b' : Monitor)
    (att : b'.attempts = a.attempts.push {beginAt := a.pos}) (act : b'.active = some a.attempts.size)
    (pos : b'.pos = a.pos) : OutE edges e p b' := by
  refine ⟨h.recE.push_gen b' att act pos, ?_⟩
  intro j q found
  rw [att] at found
  simp only [Array.getElem?_push] at found
  split at found
  · cases found; rw [h.recE.pos_eq]; exact MonReads.fresh edges p
  · exact h.out j q found

theorem feed (h : OutE edges e p a) (input : Input) : OutE edges e p (Feed a input) := by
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

theorem acceptBytes (h : OutE edges e p a) (bs : ByteArray) : OutE edges e p (acceptBytes a bs) := by
  unfold ProvableZdr.Spec.Gate.acceptBytes
  simp only [Id.run]
  repeat' split
  all_goals first
    | exact h.congr rfl rfl rfl
    | (refine modify_gen ?h _ ?w ?r ?fin
       case w => intro q w; exact w.of_eq rfl rfl rfl rfl rfl rfl rfl
       case r => intro q r; exact r.of_eq rfl rfl rfl rfl rfl
       case fin => intro q; rfl
       all_goals exact h.congr rfl rfl rfl)

theorem fileStep (h : OutE edges e p a) {e' : Edge} {c : Call} {n : Int} :
    OutE edges e p (FileStep a e' c n) := by
  rw [fileStep_def]
  simp only [Id.run]
  repeat' split
  all_goals first
    | exact h
    | exact h.congr rfl rfl rfl
    | exact h.feed _
    | (refine OutE.feed ?_ _; exact h.congr rfl rfl rfl)

theorem feed_of {b : Monitor} (h : OutE edges e p b) (b' : Monitor) (att : b'.attempts = b.attempts)
    (act : b'.active = b.active) (pos : b'.pos = b.pos) (input : Input) : OutE edges e p (Feed b' input) :=
  (h.congr att act pos).feed input

theorem pipes1_of {q : Attempt} {id : PipeId} {b : Bool}
    (h : ¬((q.pipes[1]? != some id || b) = true)) : q.pipes[1]? = some id := by
  simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, not_or, Decidable.not_not] at h
  exact h.1

set_option maxHeartbeats 4000000 in
/-- One request step keeps the invariant: the marker and the output are set from the current
PID-1 read, after the attempt's reap. -/
theorem requestStep (h : OutE edges e p a) {q : Attempt} {c : Call} {n : Int} {i : Nat}
    (act : a.active = some i) (found : a.attempts[i]? = some q) (call : e.call = some c)
    (who : ¬(c.tid != pid1) = true) (res : c.result = some n) : OutE edges e p (RequestStep a q e c n) := by
  have who' : c.tid = pid1 := by simpa using who
  have hq := h.recE.wit i q found
  have hr := h.out i q found
  have open_ := h.recE.open_ i q act found
  have cur := h.recE.cur
  rw [requestStep_def]
  generalize requestDeadlines = rd
  dsimp only [Id.run]
  repeat' split
  all_goals first
    | exact h
    | exact h.congr rfl rfl rfl
    | exact h.feed _
    | (refine OutE.feed ?_ _; exact h.congr rfl rfl rfl)
    | (refine h.modify_at act found ⟨?_, ?_⟩ ?_
       all_goals first
         | rfl
         | exact hq.of_eq rfl rfl rfl rfl rfl rfl rfl
         | exact hr.of_eq rfl rfl rfl rfl rfl)
    | (refine OutE.feed ?_ _
       refine h.modify_at act found ⟨?_, ?_⟩ ?_
       all_goals first
         | rfl
         | exact hq.of_eq rfl rfl rfl rfl rfl rfl rfl
         | exact hr.of_eq rfl rfl rfl rfl rfl)
    | (refine h.modify_at act found ⟨?_, ?_⟩ ?_
       all_goals first
         | rfl
         | exact hq.pipes_push _
         | exact hr.pipes_push _)
    | (refine OutE.feed ?_ _
       refine h.modify_at act found ⟨?_, ?_⟩ ?_
       all_goals first
         | rfl
         | exact hq.child_set_pos (child_none_of ‹_›) cur call who' ‹_› res _
         | exact hr.of_eq rfl rfl rfl rfl rfl)
    | (refine OutE.feed ?_ _
       refine h.modify_at act found ⟨?_, ?_⟩ ?_
       all_goals first
         | rfl
         | exact hq.of_eq rfl rfl (child_none_of ‹_›).symm rfl rfl rfl rfl
         | exact hr.of_eq rfl rfl rfl rfl rfl)
    | (refine h.modify_at act found ⟨?_, ?_⟩ ?_
       all_goals first
         | rfl
         | exact hq.kill_set' ‹_› open_ cur call who' ‹_› res
         | exact hr.of_eq rfl rfl rfl rfl rfl)
    | (refine OutE.feed ?_ _
       refine OutE.congr (a := ModifyAttempt a (fun x => {x with kill := some n, cleanupKilled := true}))
         ?_ rfl rfl rfl
       refine h.modify_at act found ⟨?_, ?_⟩ ?_
       all_goals first
         | rfl
         | exact hq.kill_set ‹_› open_ cur call who' ‹_› res _
         | exact hr.of_eq rfl rfl rfl rfl rfl)
    | (refine h.modify_at act found ⟨?_, ?_⟩ ?_
       all_goals first
         | rfl
         | (obtain ⟨hn, h1, h3⟩ := wait_args ‹_›
            exact hq.waited_set ‹_› open_ cur call who' ‹_› (hn ▸ res) h1 h3 ‹_›)
         | exact hr.of_eq rfl rfl rfl rfl rfl)
    | (refine h.modify_at act found ⟨?_, ?_⟩ ?_
       all_goals first
         | rfl
         | exact hq.marker_set (pipes2_eq_of ‹_›) ‹_› open_ cur
             ⟨c,_,call,who',‹_›,by simpa using ‹¬ (c.args.arg3 == 0) = true›,‹_›,‹_›,‹_›⟩
         | exact hr.marker_set hq (pipes2_eq_of ‹_›) ‹_› open_ cur
             ⟨c,_,call,who',‹_›,by simpa using ‹¬ (c.args.arg3 == 0) = true›,‹_›,‹_›,‹_›⟩)
    | (refine h.modify_at act found ⟨?_, ?_⟩ ?_
       all_goals first
         | rfl
         | exact hq.of_eq rfl rfl rfl rfl rfl rfl rfl
         | exact hr.output_set hq (pipes1_of ‹_›) ‹_› open_ cur
             ⟨c,_,call,who',‹_›,by simpa using ‹¬ (c.args.arg3 == 0) = true›,‹_›,‹_›,‹_›⟩ call res ‹_›)

end OutE

set_option maxHeartbeats 4000000 in
/-- Observing the edge at position `p` keeps the invariant (the traversal of `RecE.observe`). -/
theorem OutE.observe {model : Model} {edges : List Edge} {e : Edge} {p : Nat} {a : Monitor}
    (h : OutE edges e p a) : OutE edges e p (observe model a e) := by
  unfold ProvableZdr.Spec.Gate.observe
  unfold Id.run
  repeat inv_have_step
  refine inv_bind_forIn _ _ _ _ h ?_ ?_
  · intro op b hb
    try simp only []
    repeat' split
    all_goals try (exact hb)
    all_goals try (exact hb.congr rfl rfl rfl)
    all_goals try (exact hb.acceptBytes _)
  · intro b hb
    inv_have_step
    split
    inv_have_step
    · intro r b hb
      refine inv_bind_forIn _ _ _ _ hb ?_ ?_
      · intro raw b' hb'
        exact hb'.feed (.nsm raw)
      · intro b hb
        repeat' (first
          | inv_have_step
          | inv_ite_step
          | inv_pure_step
          | (intro)
          | (split))
        all_goals first
          | (exact hb)
          | (exact hb.congr rfl rfl rfl)
          | (exact hb.feed _)
          | (refine OutE.feed_of hb _ ?_ ?_ ?_ _ <;> rfl)
          | (refine OutE.feed_of (hb.feed .fatal) _ ?_ ?_ ?_ _ <;> rfl)
          | (exact hb.fileStep)
          | (apply OutE.requestStep hb <;> assumption)
          | (apply_assumption)
    · intro J hJ
      split
      · repeat inv_have_step
        exact hJ _ _ (hb.congr rfl rfl rfl)
      · exact hJ _ _ hb

/-- The invariant between edges. -/
structure OutAt (edges : List Edge) (a : Monitor) : Prop where
  recAt : RecAt edges a
  out : ∀ (i : Nat) (q : Attempt), a.attempts[i]? = some q → MonReads edges a.pos q

/-- Every attempt of the monitor on a trace: its marker and output reads, after the reap. -/
theorem reads_monitor (model : Model) (tr : Trace) {i : Nat} {q : Attempt}
    (index : (monitor model tr).attempts[i]? = some q) : MonReads tr.edges tr.edges.length q := by
  suffices all : OutAt tr.edges (monitor model tr) ∧ (monitor model tr).pos = tr.edges.length by
    have r := all.1.out i q index
    rw [all.2] at r
    exact r
  unfold monitor
  suffices step : ∀ (pre rest : List Edge) (a : Monitor), tr.edges = pre ++ rest → a.pos = pre.length →
      OutAt tr.edges a →
      OutAt tr.edges (rest.foldl (fun a e => {(observe model a e) with pos := a.pos + 1}) a) ∧
        (rest.foldl (fun a e => {(observe model a e) with pos := a.pos + 1}) a).pos = tr.edges.length from
    step [] tr.edges {} rfl rfl ⟨⟨by simp, by simp, by simp⟩, by simp⟩
  intro pre rest
  induction rest generalizing pre with
  | nil =>
    intro a split pos h
    simp only [List.foldl_nil]
    exact ⟨h, by rw [pos, split]; simp⟩
  | cons e rest ih =>
    intro a split pos h
    have len := congrArg List.length split
    simp only [List.length_append, List.length_cons] at len
    have cur : tr.edges[a.pos]? = some e := by rw [split, pos]; simp
    have r : OutE tr.edges e a.pos a := ⟨⟨h.recAt.wit, h.recAt.open_, rfl, cur⟩, h.out⟩
    have r' := r.observe (model := model)
    rw [List.foldl_cons]
    refine ih (pre ++ [e]) _ (by rw [split]; simp) (by show a.pos + 1 = _; simp [pos])
      ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · intro i q found
      exact (r'.recE.wit i q found).mono (by show a.pos ≤ a.pos + 1; omega)
    · exact r'.recE.open_
    · show a.pos + 1 ≤ tr.edges.length
      omega
    · intro i q found
      exact (r'.out i q found).mono (by show a.pos ≤ a.pos + 1; omega)

end ProvableZdr.Gate.Proof.KfSigkill
