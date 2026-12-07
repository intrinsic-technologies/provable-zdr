import ProvableZdr.Gate.Proof.Sub.KfSigkill.FatalDefs
import ProvableZdr.Gate.Proof.Launch.AttemptStepHistory
import ProvableZdr.Gate.Proof.Launch.AttemptMonitorHistory
import ProvableZdr.Gate.Contracts.Launch.BeforeFork
import ProvableZdr.Gate.Proof.Machine.Extra.ChildMarkerHistory
import ProvableZdr.Gate.Proof.Sub.KfSigkill.GateLive

/-! # The attempt around the child's fork

Bookkeeping for the post-fork suffix of an emitting attempt, from `SourceFacts` and the
`Invariant` fields only (never `Invariant.sourceFacts`):
* `sourceAt`: the source facts of an earlier edge;
* `site`: the history splits as `base ++ prior ++ fork :: (suffix ++ rest)`, with no outstanding
  child before the fork;
* `gate_at`: a resumable pre-exec child at a suffix edge whose earlier suffix has no exec is not
  running inode 4 (the incarnation's walk is in a setup or reporter row). -/

namespace ProvableZdr.Gate.Proof.KfSigkill
open Spec Spec.Gate LinuxUser LinuxUserPrelude
open Contracts.Attempt

/-- The source facts of an earlier edge. -/
theorem sourceAt {h : List Edge} {s : KernelState} (src : SourceFacts h s) {pre : List Edge}
    {x : Edge} {tail : List Edge} (split : h = pre ++ x :: tail) : SourceFacts pre x.before := by
  obtain ⟨held, _⟩ := src.past split
  refine ⟨held.1, held.2, ?_⟩
  intro pre' y tail' sp
  exact src.past (tail := tail' ++ x :: tail) (by rw [split, sp]; simp)

/-- The history around the fork of an attempt. -/
theorem site {h : List Edge} {s : KernelState} {w : Cursor} {idx : Nat} {q : Attempt}
    {prior : List Edge} {fork : Edge} {suffix : List Edge} {c : Call} {tid : Tid}
    (inv : Invariant installed h s w) (index : (monAt installed h).attempts[idx]? = some q)
    (split : attemptEdges ⟨h, none⟩ q = prior ++ fork :: suffix) (call : fork.call = some c)
    (who : c.tid = pid1) (nr : c.nr = 57) (result : c.result = some (Int.ofNat tid.val))
    (lo : 0 < tid.val) :
    ∃ base rest, h = (base ++ prior) ++ fork :: (suffix ++ rest) ∧
      base = (h.take (q.finishAt.getD h.length + 1)).take (q.beginAt + 1) ∧
      rest = h.drop (q.finishAt.getD h.length + 1) ∧
      outstandingChild (base ++ prior) = none := by
  have valid : (monAt installed h).valid = true := inv.endpoint.monitor
  have hsq : ∀ k < h.length, Launch.Send82Quiet (monAt installed (h.take k)) :=
    fun k hk => Launch.send82Quiet_of_invariant inv k (Nat.le_of_lt hk)
  obtain ⟨noFork, _⟩ := Launch.attempt_fork_window installed ⟨h, none⟩ valid hsq index split call
    who nr result lo
  have start := Launch.attempt_begin_no_child installed ⟨h, none⟩ valid hsq index
    (by rw [split]; simp)
  refine ⟨_, _, ?_, rfl, rfl, ChildPremises.outstanding_none_before_fork _ prior start noFork⟩
  calc h = ((h.take (q.finishAt.getD h.length + 1)).take (q.beginAt + 1) ++
        attemptEdges ⟨h, none⟩ q) ++ h.drop (q.finishAt.getD h.length + 1) := by
          simp [attemptEdges]
    _ = _ := by simp [split, List.append_assoc]

/-- The history split at a suffix edge. -/
theorem split_at {h base prior suffix rest : List Edge} {fork x : Edge} {k : Nat}
    (hist : h = (base ++ prior) ++ fork :: (suffix ++ rest)) (at_ : suffix[k]? = some x) :
    h = ((base ++ prior) ++ fork :: suffix.take k) ++ x :: (suffix.drop (k + 1) ++ rest) := by
  have lt := (List.getElem?_eq_some_iff.mp at_).1
  have eq := List.drop_eq_getElem_cons lt
  rw [(List.getElem?_eq_some_iff.mp at_).2] at eq
  rw [hist]
  conv => lhs; rw [← List.take_append_drop k suffix, eq]
  simp

/-- An edge of the suffix is an edge of the history, and the state before it carries the
invariant and the source facts. -/
theorem facts_at {h : List Edge} {s : KernelState} {w : Cursor} (inv : Invariant installed h s w)
    (src : SourceFacts h s) {pre tail : List Edge} {x : Edge} (split : h = pre ++ x :: tail) :
    (∃ v, Invariant installed pre x.before v) ∧ SourceFacts pre x.before ∧
      Engine.step P x.before x.decision = .next x.after x.events := by
  have pos : h[pre.length]? = some x := by rw [split]; simp
  obtain ⟨v, at_⟩ := inv.prefix pre.length x pos
  have cut : h.take pre.length = pre := by rw [split]; simp
  rw [cut] at at_
  refine ⟨⟨v, at_⟩, sourceAt src split, ?_⟩
  have reach : Reached installed (pre ++ x :: tail) s := split ▸ inv.reached
  exact (CallSetup.last_segment reach).1

open Extra.ChildTrack in
/-- An engine phase is entered only by an exec of the child on the walk. -/
theorem walk_engine {t : Tid} {p : AttemptChannels} {start : KernelState} {tail : List Edge}
    {ph : Extra.ChildTrack.Phase} {s : KernelState} (walk : Walk rules t p start tail ph s)
    (engine : ph = .engine ∨ ph = .engineExit) : ∃ e ∈ tail, executed e t = true := by
  revert engine
  induction walk with
  | born _ => intro engine; rcases engine with h | h <;> cases h
  | @step tail a b e _ _ change _ ih =>
    intro engine
    have ch : Changes t a e b := change
    have up : (∃ e' ∈ tail, executed e' t = true) → ∃ e' ∈ tail ++ [e], executed e' t = true := by
      rintro ⟨e', mem, ex⟩; exact ⟨e', List.mem_append_left _ mem, ex⟩
    rcases engine with rfl | rfl
    · cases a with
      | setup k => exact ⟨e, by simp, ch.2⟩
      | engine => exact up (ih (.inl rfl))
      | _ => simp [Changes] at ch
    · cases a with
      | setup k => exact ⟨e, by simp, ch.2⟩
      | engine => exact up (ih (.inl rfl))
      | engineExit => exact up (ih (.inr rfl))
      | _ => simp [Changes] at ch

/-- A resumable pre-exec child at a suffix edge whose earlier suffix has no exec of it is not
running inode 4: its incarnation is this fork, and its walk is in a setup or reporter row, whose
descriptor 5 is the output pipe's write end. -/
theorem gate_at {h : List Edge} {s : KernelState} {w : Cursor} {idx : Nat} {q : Attempt} {tid : Tid}
    {prior : List Edge} {fork : Edge} {suffix : List Edge} {c : Call}
    (inv : Invariant installed h s w) (src : SourceFacts h s)
    (index : (monAt installed h).attempts[idx]? = some q) (child : q.child = some tid)
    (split : attemptEdges ⟨h, none⟩ q = prior ++ fork :: suffix) (call : fork.call = some c)
    (who : c.tid = pid1) (nr : c.nr = 57) (result : c.result = some (Int.ofNat tid.val))
    {k : Nat} {x : Edge} (at_ : suffix[k]? = some x)
    (noExec : ∀ j y, j < k → suffix[j]? = some y → executed y tid = false)
    (resumable : (Extra.taskResume? x.before tid).isSome = true) :
    childExecutable x.before tid ≠ some 4 := by
  obtain ⟨lo, _, _⟩ := (inv.endpoint.refined.attempts.processes idx q index).child tid child
  have other : tid ≠ pid1 := by rintro rfl; exact Nat.lt_irrefl 1 lo
  have valid : (monAt installed h).valid = true := inv.endpoint.monitor
  have hsq : ∀ k < h.length, Launch.Send82Quiet (monAt installed (h.take k)) :=
    fun k hk => Launch.send82Quiet_of_invariant inv k (Nat.le_of_lt hk)
  obtain ⟨_, _, _, laterFork, _⟩ := Launch.attempt_fork_window installed ⟨h, none⟩ valid hsq index
    split call who nr result (by omega)
  obtain ⟨base, rest, hist, _, _, empty⟩ := site inv index split call who nr result (by omega)
  have hx := split_at hist at_
  obtain ⟨⟨v, invX⟩, srcX, _⟩ := facts_at inv src hx
  obtain ⟨task, found⟩ : ∃ task, x.before.external.task? tid = some task := by
    cases hf : x.before.external.task? tid with
    | none => simp [Extra.taskResume?, hf] at resumable
    | some t => exact ⟨t, rfl⟩
  obtain ⟨pre', f', tail', p, ph, cut, birth, live, walk⟩ :=
    Extra.ChildTrack.incarnation srcX.extra.childTrack invX.endpoint.refined.lifetime.domain other found
  -- the incarnation is this fork
  have kLe : k ≤ suffix.length := Nat.le_of_lt (List.getElem?_eq_some_iff.mp at_).1
  generalize hB : base ++ prior = B at cut empty
  have lenCut := congrArg List.length cut
  simp only [List.length_append, List.length_cons, List.length_take, Nat.min_eq_left kLe] at lenCut
  have same : pre' = B ∧ f' = fork ∧ tail' = suffix.take k := by
    rcases Nat.lt_trichotomy pre'.length B.length with lt | eq | gt
    · exfalso
      obtain ⟨d, hd⟩ : ∃ d, B.length - pre'.length = d + 1 := ⟨B.length - pre'.length - 1, by omega⟩
      have t1 := congrArg (List.take B.length) cut
      rw [List.take_left, List.take_append, List.take_of_length_le (by omega), hd,
        List.take_succ_cons] at t1
      have front : (pre' ++ [f']) ++ tail'.take (B.length - pre'.length - 1) = B := by
        rw [show B.length - pre'.length - 1 = d by omega, t1]
        simp
      have bad := live (B.length - pre'.length - 1) (by omega)
      rw [front, empty] at bad
      cases bad
    · obtain ⟨l, r⟩ := List.append_inj cut.symm eq
      obtain ⟨hf, ht⟩ := List.cons.inj r
      exact ⟨l, hf, ht⟩
    · exfalso
      obtain ⟨_, _, ⟨args, fcall⟩, _⟩ := birth
      have pos : (B ++ fork :: suffix.take k)[pre'.length]? = some f' := by rw [cut]; simp
      rw [List.getElem?_append_right (by omega)] at pos
      obtain ⟨d, hd⟩ : ∃ d, pre'.length - B.length = d + 1 := ⟨pre'.length - B.length - 1, by omega⟩
      rw [hd, List.getElem?_cons_succ] at pos
      have inSuffix : f' ∈ suffix := List.mem_of_mem_take (List.mem_of_getElem? pos)
      exact laterFork f' inSuffix _ _ fcall rfl rfl rfl
  obtain ⟨rfl, rfl, rfl⟩ := same
  have holds := walk.last
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp resumable
  have viaFd5 : descriptorFile? x.before tid 5 = some (Llama2c.pipeFile p.output 1) →
      childExecutable x.before tid ≠ some 4 := by
    intro output engine
    have kind := srcX.machine.childFds.engine _ 5 _ other engine output
    rcases kind with «ends» | ⟨_, inline, _⟩
    · simp [ChildStdio] at «ends»
    · rcases inline with bad | bad <;> cases bad
  cases ph with
  | setup j => exact viaFd5 (holds.2 r hr).2.2.2.2.1
  | reporter j => exact viaFd5 (holds.2.1 r hr).2.2.2.2.1
  | engine =>
    obtain ⟨e, mem, ex⟩ := walk_engine walk (.inl rfl)
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp mem
    have jk : j < k := by have := (List.getElem?_eq_some_iff.mp hj).1; simp at this; omega
    rw [List.getElem?_take_of_lt jk] at hj
    cases (noExec j e jk hj).symm.trans ex
  | engineExit =>
    obtain ⟨e, mem, ex⟩ := walk_engine walk (.inr rfl)
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp mem
    have jk : j < k := by have := (List.getElem?_eq_some_iff.mp hj).1; simp at this; omega
    rw [List.getElem?_take_of_lt jk] at hj
    cases (noExec j e jk hj).symm.trans ex
  | loaderDeath => rw [holds.2] at hr; cases hr
  | killed => rw [holds.2] at hr; cases hr
  | reporterExit => rw [holds.2] at hr; cases hr
  | retired => rw [holds.2] at found; cases found

end ProvableZdr.Gate.Proof.KfSigkill
