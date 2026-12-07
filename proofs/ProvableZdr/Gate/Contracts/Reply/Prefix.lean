import ProvableZdr.Gate.Contracts.Attempt.Monitor

namespace ProvableZdr.Gate.Contracts.Reply
open Spec Spec.Gate
open ProvableZdr.Gate.Contracts.Attempt (modifyAttempt_def modifyAttempt_get feed_def fileStep_def requestStep_def)

set_option quotPrecheck false
local notation "ModifyAttempt" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.modifyAttempt
local notation "Feed" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.feed
local notation "FileStep" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.fileStep
local notation "RequestStep" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.requestStep

def Recorded (q : Spec.Gate.Attempt) : Prop :=
  ∀ f bytes, q.emittedReply = some (f, bytes) →
    0 < bytes.size ∧ bytes = f.encode.extract 0 bytes.size

def Records (qs : Array Spec.Gate.Attempt) : Prop :=
  ∀ (j : Nat) (q : Spec.Gate.Attempt), qs[j]? = some q → Recorded q

def Prefixes (a : Monitor) : Prop := a.valid = true → Records a.attempts

theorem Prefixes.keep {a b} (h : Prefixes a) (attempts : b.attempts = a.attempts)
    (valid : b.valid = true → a.valid = true) : Prefixes b :=
  fun ok j q found => h (valid ok) j q (attempts ▸ found)

private theorem modify_valid (a : Monitor) (f : Spec.Gate.Attempt → Spec.Gate.Attempt) :
    (ModifyAttempt a f).valid = a.valid := by rw [modifyAttempt_def]; split <;> rfl

theorem Prefixes.modify {a : Monitor} (h : Prefixes a) (g : Spec.Gate.Attempt → Spec.Gate.Attempt)
    (update : a.valid = true → ∀ j q, a.active = some j → a.attempts[j]? = some q → Recorded q → Recorded (g q)) :
    Prefixes (ModifyAttempt a g) := by
  intro ok j q found
  rw [modify_valid] at ok
  rw [modifyAttempt_get] at found
  split at found
  · rename_i active
    obtain ⟨old, head, rfl⟩ := Option.map_eq_some_iff.mp found
    exact update ok j old active head (h ok j old head)
  · exact h ok j q found

theorem Prefixes.modifyOther {a : Monitor} (h : Prefixes a) (g : Spec.Gate.Attempt → Spec.Gate.Attempt)
    (kept : ∀ q, (g q).emittedReply = q.emittedReply) : Prefixes (ModifyAttempt a g) :=
  h.modify g fun _ _ q _ _ prev f bs emitted => prev f bs ((kept q) ▸ emitted)

private theorem sameFrame {f g : Frame} (yes : (f != g) = false) : f = g := by
  obtain ⟨x, a⟩ := f
  obtain ⟨y, b⟩ := g
  change (!(x == y && a == b)) = false at yes
  simp only [Bool.not_eq_false', Bool.and_eq_true, beq_iff_eq] at yes
  obtain ⟨rfl, rfl⟩ := yes
  rfl

private theorem extend {a : Monitor} {q : Spec.Gate.Attempt} {f : Frame} {bs : ByteArray}
    (old : Recorded q) (nonempty : bs.isEmpty = false)
    (size : ((q.emittedReply.map Prod.snd).getD .empty).size = a.sentBytes)
    (same : q.emittedReply.any (fun prev => prev.1 != f) = false)
    (chunk : bs = f.encode.extract a.sentBytes (a.sentBytes+bs.size)) :
    Recorded {q with emittedReply := some (f, (q.emittedReply.map Prod.snd).getD .empty ++ bs)} := by
  intro reply sent emission
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj emission)
  let prior := (q.emittedReply.map Prod.snd).getD .empty
  have prefixEq : prior = f.encode.extract 0 a.sentBytes := by
    cases recorded : q.emittedReply with
    | none =>
      have start : a.sentBytes = 0 := by simpa [recorded] using size.symm
      simp [prior, recorded, start]
    | some pair =>
      obtain ⟨g, bytes⟩ := pair
      have : (g != f) = false := by simpa [recorded] using same
      have frame := sameFrame this
      have len : bytes.size = a.sentBytes := by simpa [recorded] using size
      simpa only [prior, recorded, Option.map_some, Option.getD_some, ← len, frame] using
        (old g bytes recorded).2
  change 0 < (prior ++ bs).size ∧ prior ++ bs = f.encode.extract 0 (prior ++ bs).size
  have positive : 0 < bs.size := by
    change (bs.size == 0) = false at nonempty
    have nz : bs.size ≠ 0 := fun z => by simp [z] at nonempty
    omega
  rw [ByteArray.size_append, show prior.size = a.sentBytes from size]
  refine ⟨by omega, ?_⟩
  rw [ByteArray.extract_eq_extract_append_extract (a := f.encode) a.sentBytes (Nat.zero_le _) (Nat.le_add_right _ _)]
  exact congr (congrArg HAppend.hAppend prefixEq) chunk

private theorem changed {a : Monitor} (h : Prefixes a) (q : Spec.Gate.Attempt) (f : Frame) (bs : ByteArray)
    (found : a.active.bind (a.attempts[·]?) = some q) (nonempty : bs.isEmpty = false)
    (size : ((q.emittedReply.map Prod.snd).getD .empty).size = a.sentBytes)
    (same : q.emittedReply.any (fun prev => prev.1 != f) = false) :
    let stop := a.sentBytes+bs.size
    let b := {a with valid := a.valid && stop ≤ f.encode.size && bs == f.encode.extract a.sentBytes stop, sentBytes := stop}
    Prefixes (ModifyAttempt b fun x => {x with emittedReply := some (f, (q.emittedReply.map Prod.snd).getD .empty ++ bs)}) := by
  intro stop b
  have valid (yes : b.valid = true) : a.valid = true ∧ bs = f.encode.extract a.sentBytes stop := by
    change ((_ && _) && _) = true at yes
    simp only [Bool.and_eq_true, beq_iff_eq] at yes
    exact ⟨yes.1.1, yes.2⟩
  apply (h.keep (b := b) rfl (fun yes => (valid yes).1)).modify
  intro yes j old active index good
  have act : a.active = some j := active
  have atIndex : a.attempts[j]? = some old := index
  have eq : old = q := Option.some.inj ((show a.active.bind (a.attempts[·]?) = some old by simp [act, atIndex]).symm.trans found)
  subst old
  exact extend good nonempty size same (valid yes).2

theorem Prefixes.accept {a : Monitor} (h : Prefixes a) (bs : ByteArray) : Prefixes (acceptBytes a bs) := by
  unfold acceptBytes
  simp only [Id.run]
  repeat' split
  all_goals first
    | (apply changed h <;> first | assumption | (simp_all [Bool.or_eq_true]; done))
    | (intro ok; change false = true at ok; cases ok)
    | (intro ok; change (_ && _ && _) = true at ok
       rw [Bool.and_eq_true, Bool.and_eq_true] at ok
       exact h ok.1.1)

private theorem records_modify {a : Monitor} {f : Spec.Gate.Attempt → Spec.Gate.Attempt} (good : Records a.attempts)
    (keep : ∀ q, (f q).emittedReply = q.emittedReply) : Records (ModifyAttempt a f).attempts := by
  intro j q found
  rw [modifyAttempt_get] at found
  split at found
  · obtain ⟨old, pos, rfl⟩ := Option.map_eq_some_iff.mp found
    exact fun fr bs eq => good j old pos fr bs ((keep old) ▸ eq)
  · exact good j q found

private theorem records_push {qs : Array Spec.Gate.Attempt} (good : Records qs) (p : Nat) :
    Records (qs.push {beginAt := p}) := by
  intro j q found
  rw [Array.getElem?_push] at found
  split at found
  · cases found; exact fun _ _ impossible => by cases impossible
  · exact good j q found

set_option maxHeartbeats 800000 in
theorem Prefixes.feed {a : Monitor} (h : Prefixes a) (input : Input) : Prefixes (Feed a input) := by
  rw [feed_def]
  simp only [Id.run]
  repeat' split
  all_goals intro ok
  all_goals dsimp only [pure] at ok ⊢
  all_goals try simp only [modify_valid] at ok
  all_goals first
    | contradiction
    | exact h ok
    | exact records_push (h ok) _
    | (refine records_modify ?_ (fun _ => rfl); exact h ok)

end ProvableZdr.Gate.Contracts.Reply
