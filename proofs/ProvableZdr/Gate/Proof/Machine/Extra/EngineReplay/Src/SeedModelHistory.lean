import ProvableZdr.Gate.Proof.Files.ModelObserve
import ProvableZdr.Gate.Contracts.Reply.Complete

/-! Copy of the monitor-only accounting from Files.ModelHistory.

One observed edge keeps the bytes accounted for inode 7, or is the creating open, or is a
PID 1 write that appends its checked buffer (`observe_stored`). The accounting facts hold on
every valid history (`acct_history`), which gives `stored_snoc`. -/

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.SeedModelProof
open ProvableZdr.Gate.Proof.Files
open Spec Spec.Gate LinuxUser LinuxUserPrelude
open ProvableZdr.Gate.Contracts.Attempt (feed_def fileStep_def)
open ProvableZdr.Gate.Contracts.Reply (Cls cls valid_prefix)

set_option quotPrecheck false
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false
local notation "Feed" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.feed
local notation "RequestStep" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.requestStep
local notation "FileStep" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.fileStep

/-- The file handler never regains validity. -/
theorem fileStep_valid (b : Monitor) (e : Edge) (c : Call) (n : Int)
    (valid : (FileStep b e c n).valid = true) : b.valid = true := by
  revert valid
  rw [fileStep_def]
  dsimp only [Id.run, pure]
  repeat' split
  all_goals first
    | exact id
    | (intro v; exact Bool.noConfusion v)
    | (intro v
       have v0 := feed_valid _ _ v
       first | exact v0 | (simp only [Bool.and_eq_true] at v0; exact v0.1))
    | (intro v; simp only [Bool.and_eq_true] at v; exact v.1)

/-- The edge is a PID 1 write at the end of the accounted bytes, and its buffer is appended. -/
def Appended (a : Monitor) (e : Edge) (x : Monitor) : Prop :=
  Tracked (cls a.session.phase) ∧
    ∃ c f n bytes, e.call = some c ∧ c.tid = pid1 ∧ c.nr = 1 ∧ e.callFile c = some f ∧
      f.target = .file 7 ∧ c.result = some n ∧ 0 < n ∧ f.offset = (stored a).length ∧
      memory e.before pid1 c.args.arg2.toNat n.toNat = some bytes ∧
      stored x = stored a ++ bytes.toList

private theorem of_fileStep {a next : Monitor} {e : Edge} {c : Call} {n : Int} (acct : Acct a)
    (gen : Gen a next) (call : e.call = some c) (pid : c.tid = pid1) (result : c.result = some n)
    (valid : (FileStep next e c n).valid = true) :
    Acct (FileStep next e c n) ∧ (Tracked (cls (FileStep next e c n).session.phase) →
      (Tracked (cls a.session.phase) ∧ stored (FileStep next e c n) = stored a ∧
        (c.nr = 1 → ∀ f, e.callFile c = some f → f.target = .file 7 →
          ∀ kw keys j, next.session.phase = .writing kw keys j → n = -4)) ∨
      (GoodCreate e ∧ stored (FileStep next e c n) = []) ∨
      Appended a e (FileStep next e c n)) := by
  obtain ⟨acctNext, back⟩ := stored_gen acct gen (fileStep_valid _ _ _ _ valid)
  obtain ⟨ax, out⟩ := fileStep_stored acctNext valid
  refine ⟨ax, fun t => ?_⟩
  rcases out t with ⟨tn, same, quiet⟩ | ⟨nr, pos, name, flags, mode, empty⟩ |
    ⟨tn, f, bytes, nr, file, target, pos, offset, buffer, grown⟩
  · obtain ⟨ta, eq⟩ := back tn
    exact .inl ⟨ta, same.trans eq, quiet⟩
  · exact .inr (.inl ⟨⟨c, n, call, pid, nr, result, pos, name, flags, mode⟩, empty⟩)
  · obtain ⟨ta, eq⟩ := back tn
    exact .inr (.inr ⟨ta, c, f, n, bytes, call, pid, nr, file, target, result, pos,
      by rw [← eq]; exact offset, buffer, by rw [← eq]; exact grown⟩)

/-- One observed edge on a monitor with the accounting facts. -/
theorem observe_stored {a : Monitor} {e : Edge} (acct : Acct a)
    (valid : (observe installed a e).valid = true) :
    Acct (observe installed a e) ∧ (Tracked (cls (observe installed a e).session.phase) →
      (Tracked (cls a.session.phase) ∧ stored (observe installed a e) = stored a ∧ QuietWriter e) ∨
      (GoodCreate e ∧ stored (observe installed a e) = []) ∨
      Appended a e (observe installed a e)) := by
  have acctX : Acct (observe installed a e) := by
    rcases observe_out a e with gen | ⟨next, c, n, gen, call, pid, result, eq⟩
    · exact (stored_gen acct gen valid).1
    · rw [eq] at valid ⊢
      exact (of_fileStep acct gen call pid result valid).1
  refine ⟨acctX, fun tracked => ?_⟩
  by_cases loud : ∃ c f n, e.call = some c ∧ c.tid = pid1 ∧ c.nr = 1 ∧ e.callFile c = some f ∧
      f.target = .file 7 ∧ c.result = some n ∧ n ≠ -4
  · obtain ⟨c, f, n, call, pid, nr, file, target, result, notIntr⟩ := loud
    obtain ⟨next, gen, out⟩ := observe_model_write installed a e call pid nr file target result
    rcases out with bad | ⟨⟨kw, keys, j, phase⟩, eq | ⟨i, q, active, found, eq⟩⟩
    · rw [valid] at bad; cases bad
    · rw [eq] at valid tracked ⊢
      rcases (of_fileStep acct gen call pid result valid).2 tracked with
        ⟨_, _, quiet⟩ | create | grown
      · exact absurd (quiet nr f file target kw keys j phase) notIntr
      · exact .inr (.inl create)
      · exact .inr (.inr grown)
    · exfalso
      rw [eq] at valid
      have nextValid := (requestStep_eff next q e c n).2.1 valid
      obtain ⟨acctNext, _⟩ := stored_gen acct gen nextValid
      have wr : stage next.session = .writing j := by simp [stage, cls, Stage.of, phase]
      obtain ⟨_, _, _, _, _, _, noAtt⟩ := acctNext.writing j wr
      have := (Array.getElem?_eq_some_iff.mp found).1
      omega
  · have quiet : QuietWriter e := by
      intro c call pid
      refine ⟨fun nr flags => ?_, fun nr f file target => ?_⟩
      · cases result : c.result with
        | none => rfl
        | some n =>
          rcases observe_truncate installed a e call pid nr flags result with bad | done
          · rw [valid] at bad; cases bad
          · exact (not_tracked_done done tracked).elim
      · cases result : c.result with
        | none => exact .inl rfl
        | some n =>
          by_cases intr : n = -4
          · exact .inr (by rw [intr])
          · exact (loud ⟨c, f, n, call, pid, nr, file, target, result, intr⟩).elim
    rcases observe_out a e with gen | ⟨next, c, n, gen, call, pid, result, eq⟩
    · obtain ⟨ta, same⟩ := (stored_gen acct gen valid).2 tracked
      exact .inl ⟨ta, same, quiet⟩
    · rw [eq] at valid tracked ⊢
      rcases (of_fileStep acct gen call pid result valid).2 tracked with
        ⟨ta, same, _⟩ | create | grown
      · exact .inl ⟨ta, same, quiet⟩
      · exact .inr (.inl create)
      · exact .inr (.inr grown)

/-! ## Histories -/

theorem Acct.congr {a b : Monitor} (acct : Acct a) (session : b.session = a.session)
    (attempts : b.attempts.size = a.attempts.size) (fileBytes : b.fileBytes = a.fileBytes) :
    Acct b := by
  refine ⟨fun p => ?_, fun j p => ?_, fun j p => ?_⟩
  · rw [session] at p ⊢; rw [attempts]; exact acct.pre p
  · rw [session] at p ⊢; rw [attempts, fileBytes]; exact acct.weights j p
  · rw [session] at p ⊢; rw [attempts, fileBytes]; exact acct.writing j p

theorem stored_congr {a b : Monitor} (session : b.session = a.session)
    (fileBytes : b.fileBytes = a.fileBytes) : stored b = stored a := by
  rw [stored_eq, stored_eq, session, fileBytes]

private theorem take_succ_of {h : List Edge} {k : Nat} {e : Edge} (he : h[k]? = some e) :
    h.take (k+1) = h.take k ++ [e] := by
  rw [List.take_add_one, he]; rfl

private theorem take_succ_of_none {h : List Edge} {k : Nat} (he : h[k]? = none) :
    h.take (k+1) = h.take k := by
  have : h.length ≤ k := List.getElem?_eq_none_iff.mp he
  rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]

private theorem snoc_fields (h : List Edge) (e : Edge) :
    (monAt installed (h ++ [e])).session = (observe installed (monAt installed h) e).session ∧
    (monAt installed (h ++ [e])).attempts = (observe installed (monAt installed h) e).attempts ∧
    (monAt installed (h ++ [e])).fileBytes = (observe installed (monAt installed h) e).fileBytes ∧
    (monAt installed (h ++ [e])).valid = (observe installed (monAt installed h) e).valid := by
  simp [monAt, monitor, List.foldl_append]

/-- The accounting facts hold after every prefix of a valid history. -/
theorem acct_prefix (h : List Edge) (valid : (monAt installed h).valid = true) (k : Nat) :
    Acct (monAt installed (h.take k)) := by
  induction k with
  | zero =>
    have boot : stage (monAt installed (h.take 0)).session = .pre := rfl
    refine ⟨fun _ => ⟨rfl, rfl⟩, fun j p => ?_, fun j p => ?_⟩
    · rw [boot] at p; cases p
    · rw [boot] at p; cases p
  | succ k ih =>
    cases hk : h[k]? with
    | none => rw [take_succ_of_none hk]; exact ih
    | some e =>
      obtain ⟨session, attempts, fileBytes, same⟩ := snoc_fields (h.take k) e
      have v : (monAt installed (h.take k ++ [e])).valid = true := by
        apply valid_prefix (suffix := h.drop (k+1))
        rw [← take_succ_of hk, List.take_append_drop]; exact valid
      rw [same] at v
      rw [take_succ_of hk]
      exact Acct.congr (observe_stored ih v).1 session (congrArg Array.size attempts) fileBytes

theorem acct_history (h : List Edge) (valid : (monAt installed h).valid = true) :
    Acct (monAt installed h) := by
  have := acct_prefix h valid h.length
  rwa [List.take_length] at this

/-- One edge after a valid history, ending in a tracked phase: the accounted bytes are kept
(and a PID 1 model writer is quiet), or the edge is the creating open and nothing is
accounted yet, or it is a PID 1 write at the end of the accounted bytes whose buffer is
appended. -/
theorem stored_snoc (h : List Edge) (e : Edge)
    (valid : (monAt installed (h ++ [e])).valid = true)
    (tracked : Tracked (cls (monAt installed (h ++ [e])).session.phase)) :
    (Tracked (cls (monAt installed h).session.phase) ∧
      stored (monAt installed (h ++ [e])) = stored (monAt installed h) ∧ QuietWriter e) ∨
    (GoodCreate e ∧ stored (monAt installed (h ++ [e])) = []) ∨
    (Tracked (cls (monAt installed h).session.phase) ∧
      ∃ c f n bytes, e.call = some c ∧ c.tid = pid1 ∧ c.nr = 1 ∧ e.callFile c = some f ∧
        f.target = .file 7 ∧ c.result = some n ∧ 0 < n ∧
        f.offset = (stored (monAt installed h)).length ∧
        memory e.before pid1 c.args.arg2.toNat n.toNat = some bytes ∧
        stored (monAt installed (h ++ [e])) = stored (monAt installed h) ++ bytes.toList) := by
  obtain ⟨session, attempts, fileBytes, same⟩ := snoc_fields h e
  have acct := acct_history h (valid_prefix (suffix := [e]) valid)
  rw [same] at valid
  rw [session] at tracked
  rw [stored_congr session fileBytes]
  rcases (observe_stored acct valid).2 tracked with keep | create | grown
  · exact .inl keep
  · exact .inr (.inl create)
  · exact .inr (.inr grown)

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.SeedModelProof
