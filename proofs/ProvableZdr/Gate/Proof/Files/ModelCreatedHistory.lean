import ProvableZdr.Gate.Proof.Files.ModelCreatedMonitor
import ProvableZdr.Gate.Proof.Files.GoodCreatePresent
import ProvableZdr.Gate.Contracts.Reply.MonitorRel
import ProvableZdr.Gate.Contracts.Reply.Complete
import ProvableZdr.Gate.Contracts.Attempt.Wait
import ProvableZdr.Gate.Proof.Machine.HistoryInduction
import ProvableZdr.Gate.Proof.Machine.Extra.BlockedOperands

/-! # Every recorded attempt follows the creating open

Before the creating open the monitor keeps its pre-create state, which has no attempt
(`Kept.observe`). A new attempt records the position of the edge that pushed it
(`observe_rel`), so a valid monitor's attempts each begin at or after a `GoodCreate` edge.
That edge installed inode 7 (`good_create_present`). -/

namespace ProvableZdr.Gate.Proof.Files
open Spec Spec.Gate LinuxUser LinuxUserPrelude
open ProvableZdr.Gate.Contracts.Reply (observe_rel valid_prefix)
open ProvableZdr.Gate.Contracts.Attempt (recAt_monitor)

/-- Some edge among the first `k` is the creating open. -/
def CreatedBy (h : List Edge) (k : Nat) : Prop := ∃ j e, j < k ∧ h[j]? = some e ∧ GoodCreate e

private theorem take_succ_of {h : List Edge} {k : Nat} {e : Edge} (he : h[k]? = some e) :
    h.take (k+1) = h.take k ++ [e] := by
  rw [List.take_add_one, he]; rfl

private theorem take_succ_of_none {h : List Edge} {k : Nat} (he : h[k]? = none) :
    h.take (k+1) = h.take k := by
  have : h.length ≤ k := List.getElem?_eq_none_iff.mp he
  rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]

private theorem snoc_fields (h : List Edge) (e : Edge) :
    (monAt installed (h ++ [e])).attempts = (observe installed (monAt installed h) e).attempts ∧
    (monAt installed (h ++ [e])).active = (observe installed (monAt installed h) e).active ∧
    (monAt installed (h ++ [e])).session = (observe installed (monAt installed h) e).session ∧
    (monAt installed (h ++ [e])).valid = (observe installed (monAt installed h) e).valid := by
  simp [monAt, monitor, List.foldl_append]

private theorem Kept.fields {a b : Monitor} (h : Kept a) (att : b.attempts = a.attempts)
    (act : b.active = a.active) (ses : b.session = a.session) (val : b.valid = a.valid) : Kept b :=
  Kept.record h ses att act (fun v => by rw [← val]; exact v)

/-- Without a creating open among the first `k` edges, the monitor keeps the pre-create state. -/
theorem kept_prefix (h : List Edge) (k : Nat) (none : ¬CreatedBy h k) :
    Kept (monAt installed (h.take k)) := by
  induction k with
  | zero => exact .inr ⟨trivial, rfl, rfl⟩
  | succ k ih =>
    have earlier : ¬CreatedBy h k := fun ⟨j, e, lt, pos, good⟩ => none ⟨j, e, by omega, pos, good⟩
    cases hk : h[k]? with
    | none => rw [take_succ_of_none hk]; exact ih earlier
    | some e =>
      have not : ¬GoodCreate e := fun good => none ⟨k, e, by omega, hk, good⟩
      have step := (ih earlier).observe (model := installed) (e := e) not
      obtain ⟨att, act, ses, val⟩ := snoc_fields (h.take k) e
      rw [take_succ_of hk]
      exact step.fields att act ses val

/-- In a valid monitor, every attempt recorded after `k` edges begins after a creating open. -/
theorem attempts_created (h : List Edge) (valid : (monAt installed h).valid = true) (k : Nat) :
    ∀ (j : Nat) (q : Attempt), (monAt installed (h.take k)).attempts[j]? = some q →
      CreatedBy h (q.beginAt + 1) := by
  induction k with
  | zero => intro j q found; simp [monAt, monitor] at found
  | succ k ih =>
    intro j q found
    cases hk : h[k]? with
    | none => rw [take_succ_of_none hk] at found; exact ih j q found
    | some e =>
      rw [take_succ_of hk] at found
      obtain ⟨att, _, _, _⟩ := snoc_fields (h.take k) e
      rw [att] at found
      obtain ⟨_, _, keep, _, new⟩ := observe_rel installed (monAt installed (h.take k)) e
      by_cases old : j < (monAt installed (h.take k)).attempts.size
      · obtain ⟨q', h', ⟨b, _, _⟩, _⟩ :=
          keep j _ (Array.getElem?_eq_getElem old)
        rw [found] at h'
        cases h'
        rw [b]
        exact ih j _ (Array.getElem?_eq_getElem old)
      · have begin := new j q (by omega) found
        have pos : (monAt installed (h.take k)).pos = k := by
          rw [(recAt_monitor installed ⟨h.take k, none⟩).2, List.length_take]
          have : k < h.length := (List.getElem?_eq_some_iff.mp hk).1
          omega
        rw [pos] at begin
        rw [begin]
        apply Classical.byContradiction
        intro none
        have v : (monAt installed (h.take (k+1))).valid = true := by
          apply valid_prefix (suffix := h.drop (k+1))
          rw [List.take_append_drop]; exact valid
        rcases kept_prefix h (k+1) none with bad | pre
        · rw [bad] at v; cases v
        · have size := pre.empty
          rw [take_succ_of hk, att] at size
          have := (Array.getElem?_eq_some_iff.mp found).1
          omega

theorem created_of_attempt {h : List Edge} (valid : (monAt installed h).valid = true) {i : Nat} {q : Attempt}
    (found : (monAt installed h).attempts[i]? = some q) : CreatedBy h (q.beginAt + 1) :=
  attempts_created h valid h.length i q (by rw [List.take_length]; exact found)

/-- Copy of the private `member_step` (`SavedCreate.lean`). -/
private theorem member_step {h s} (reached : Reached installed h s) :
    ∀ e ∈ h, Engine.step P e.before e.decision = .next e.after e.events := by
  induction reached with
  | boot => simp
  | snoc prior accepted ih =>
    intro e mem
    rcases List.mem_append.mp mem with earlier | last
    · exact ih e earlier
    · cases List.mem_singleton.mp last
      exact accepted

/-- A creating open in an invariant history created inode 7 as a new regular file. It is a
reply: PID 1 is never blocked inside `open` at the source of an archived edge
(`Extra.KernelStop.pid1_open_not_blocked_at`), so the call is not completed by a resume. -/
theorem good_effect {h s w} (inv : Invariant installed h s w) {j : Nat} {e : Edge} (pos : h[j]? = some e)
    (good : GoodCreate e) :
    ∃ fs parent name md,
      e.after.external.fileSystem = LinuxUser.FileSystem.createRegular fs parent name md 7 := by
  obtain ⟨c, n, call, pid, nr, result, nonneg, _, flags, _⟩ := good
  have mem : e ∈ h := List.mem_of_getElem? pos
  have step := member_step inv.reached e mem
  obtain ⟨prior, snap⟩ := inv.snapshots j e pos
  have only := (inv.edges e mem).files
  obtain ⟨before, d, after, es⟩ := e
  cases d
  case reply =>
    exact good_create_effect snap.endpoint.pid1Process snap.endpoint.pid1Quiet step call pid nr
      flags result nonneg only
  case resume =>
    obtain ⟨who, task, entry, w, found, phase, number, _, _⟩ :=
      ProvableZdr.Gate.Contracts.Attempt.call_resume rfl call
    have same := who.symm.trans pid
    subst same
    exact absurd (number ▸ nr)
      (Extra.KernelStop.pid1_open_not_blocked_at inv.sourceFacts mem found phase)
  all_goals simp [Edge.call] at call

/-- A creating open in an invariant history installed inode 7. -/
theorem good_present {h s w} (inv : Invariant installed h s w) {j : Nat} {e : Edge} (pos : h[j]? = some e)
    (good : GoodCreate e) : modelPresent e.after.external := by
  obtain ⟨fs, parent, name, md, after⟩ := good_effect inv pos good
  unfold modelPresent
  rw [after]
  change ((_ : Std.TreeMap _ _ _).insert 7 md)[7]?.isSome = true
  simp

end ProvableZdr.Gate.Proof.Files
