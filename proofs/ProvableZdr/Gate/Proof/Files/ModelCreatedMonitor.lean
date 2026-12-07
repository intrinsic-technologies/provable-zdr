import ProvableZdr.Gate.Contracts.Attempt.Observe
import ProvableZdr.Gate.Contracts.Reply.Observation
import ProvableZdr.Gate.Proof.Files.WriterCreatePhase

/-! # The monitor leaves the pre-create phases only at the creating open

Before the model file is created the session stays in a `BeforeModelCreated` phase with no
attempt. One observed edge keeps that, or leaves the monitor invalid, unless it is PID 1's
successful `open("/m", 0x800c1, 0o444)` (`GoodCreate`). -/

namespace ProvableZdr.Gate.Proof.Files
open Spec Spec.Gate LinuxUser LinuxUserPrelude
open ProvableZdr.Gate.Contracts.Attempt (feed_def fileStep_def modifyAttempt_def inv_bind_forIn)
open ProvableZdr.Gate.Contracts.Reply (ObserverRule)

set_option quotPrecheck false
local notation "ModifyAttempt" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.modifyAttempt
local notation "Feed" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.feed
local notation "RequestStep" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.requestStep
local notation "FileStep" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.fileStep

/-- The monitor before the model file exists. -/
structure PreCreate (a : Monitor) : Prop where
  phase : BeforeModelCreated a.session.phase
  empty : a.attempts.size = 0
  idle : a.active = none

/-- PID 1's successful creating open as the monitor checks it. -/
def GoodCreate (e : Edge) : Prop :=
  ∃ c n, e.call = some c ∧ c.tid = pid1 ∧ c.nr = 2 ∧ c.result = some n ∧ 0 ≤ n ∧
    memory e.before pid1 c.args.arg1.toNat 3 = some ("/m".toUTF8.push 0) ∧
    c.args.arg2 = 0x800c1 ∧ c.args.arg3 = 0o444

/-- What one edge keeps: an invalid monitor, or the pre-create state. -/
def Kept (a : Monitor) : Prop := a.valid = false ∨ PreCreate a

theorem PreCreate.congr {a b : Monitor} (h : PreCreate a) (session : b.session = a.session)
    (attempts : b.attempts = a.attempts) (active : b.active = a.active) : PreCreate b :=
  ⟨session ▸ h.phase, attempts ▸ h.empty, active ▸ h.idle⟩

private theorem modify_idle {a : Monitor} (idle : a.active = none) (f) : ModifyAttempt a f = a := by
  rw [modifyAttempt_def]; split <;> simp_all

private theorem feed_invalid {a : Monitor} (bad : a.valid = false) (input : Input) :
    (Feed a input).valid = false := by
  rw [feed_def]
  dsimp only [Id.run]
  repeat' split
  all_goals simp_all [pure, modifyAttempt_def]
  all_goals split <;> simp_all

private theorem feed_pre {a : Monitor} (h : PreCreate a) (input : Input)
    (missing : ∀ kw keys, a.session.phase = .creating kw keys → input ≠ .fileResult true) :
    Kept (Feed a input) := by
  have next := before_model_created_step input h.phase missing
  rw [feed_def]
  dsimp only [Id.run]
  repeat' split
  all_goals first
    | (left; rfl)
    | (right; exact ⟨next, h.empty, h.idle⟩)
    | (right; rw [modify_idle h.idle]; exact ⟨next, h.empty, h.idle⟩)
    | (exfalso; rename_i heq _ _; rw [heq] at next; exact next)
    | (exfalso; rename_i heq _; rw [heq] at next; exact next)
    | (exfalso; rename_i heq; rw [heq] at next; exact next)
    | skip
  all_goals dsimp only [pure]
  all_goals first
    | (right; rw [modify_idle h.idle]; exact ⟨next, h.empty, h.idle⟩)
    | (right; simp only [modify_idle, h.idle]; exact ⟨by simpa using next, by simpa using h.empty, by simp [h.idle]⟩)
    | skip
  all_goals done

theorem Kept.feed {a : Monitor} (h : Kept a) (input : Input)
    (missing : ∀ kw keys, a.session.phase = .creating kw keys → input ≠ .fileResult true) :
    Kept (Feed a input) := by
  rcases h with bad | pre
  · exact .inl (feed_invalid bad input)
  · exact feed_pre pre input missing

theorem Kept.record {a b : Monitor} (h : Kept a) (session : b.session = a.session)
    (attempts : b.attempts = a.attempts) (active : b.active = a.active)
    (valid : b.valid = true → a.valid = true) : Kept b := by
  rcases h with bad | pre
  · left
    cases ok : b.valid with
    | false => rfl
    | true => simp [valid ok] at bad
  · exact .inr (pre.congr session attempts active)

/-- The file results: only the creating open's success leaves the pre-create phases. -/
theorem Kept.fileStep {a : Monitor} {e : Edge} {c : Call} {n : Int} (h : Kept a)
    (no : ∀ kw keys, a.session.phase = .creating kw keys → c.nr = 2 → 0 ≤ n →
      memory e.before pid1 c.args.arg1.toNat 3 = some ("/m".toUTF8.push 0) →
      c.args.arg2 = 0x800c1 → c.args.arg3 = 0o444 → False) :
    Kept (FileStep a e c n) := by
  rw [fileStep_def]
  dsimp only [Id.run]
  split
  · rename_i kw keys phase
    split
    · exact h
    · rename_i nr
      have two : c.nr = 2 := by simpa using nr
      let good := memory e.before pid1 c.args.arg1.toNat 3 == some ("/m".toUTF8.push 0) &&
        c.args.arg2 == 0x800c1 && c.args.arg3 == 0o444
      by_cases ok : good = true
      · obtain ⟨⟨p1, p2⟩, p3⟩ : (memory e.before pid1 c.args.arg1.toNat 3 = some ("/m".toUTF8.push 0) ∧
            c.args.arg2 = 0x800c1) ∧ c.args.arg3 = 0o444 := by
          simpa [good, Bool.and_eq_true] using ok
        by_cases pos : 0 ≤ n
        · exact (no kw keys phase two pos p1 p2 p3).elim
        · show Kept (Feed _ _)
          refine Kept.feed (a := { a with valid := a.valid && good, fileBytes := 0 })
            (Kept.record h rfl rfl rfl (fun v => by
              simp only [Bool.and_eq_true] at v; exact v.1)) _ ?_
          intro _ _ _ eq
          simp only [Input.fileResult.injEq, decide_eq_true_eq] at eq
          exact pos eq
      · have bad : good = false := by simpa using ok
        left
        apply feed_invalid
        show (a.valid && good) = false
        simp [bad]
  · rename_i kw keys j phase
    rcases h with bad | pre
    · left
      dsimp only [pure]
      repeat' split
      all_goals first
        | exact bad
        | rfl
        | (apply feed_invalid; simp [bad])
        | simp [bad]
    · have before := pre.phase
      rw [phase] at before
      exact before.elim
  · exact h


private theorem modify_valid (a : Monitor) (g : Spec.Gate.Attempt → Spec.Gate.Attempt) :
    (ModifyAttempt a g).valid = a.valid := by rw [modifyAttempt_def]; split <;> rfl

/-- Copy of the private `Contracts.Reply.invalidRule`: an invalid monitor stays invalid. -/
private theorem invalidRule : ObserverRule (fun a => a.valid = false) where
  keep := by
    intro a b bad _ valid
    cases hb : b.valid with
    | false => rfl
    | true => simpa [bad] using valid hb
  invalid := id
  modifyOther := fun h g _ => (modify_valid _ g).trans h
  feed := by
    intro a bad input
    rw [feed_def]
    dsimp only [Id.run]
    repeat' split
    all_goals simp_all [pure,modify_valid]
  accept := by
    intro a bad bs
    unfold acceptBytes
    dsimp only [Id.run]
    repeat' split
    all_goals simp_all [pure,modify_valid]

theorem Kept.acceptBytes {a : Monitor} (h : Kept a) (bs : ByteArray) : Kept (acceptBytes a bs) := by
  rcases h with bad | pre
  · exact .inl (invalidRule.accept bad bs)
  · unfold ProvableZdr.Spec.Gate.acceptBytes
    dsimp only [Id.run]
    simp only [pre.idle, Option.bind_none]
    split
    · dsimp only [pure]
      split
      · exact Kept.record (.inr pre) rfl rfl (by simp [pre.idle]) (by
          intro v; simp only [Bool.and_eq_true] at v; exact v.1.1)
      · left; rfl
    · left; rfl

/-- The request handlers run only with an active attempt, which the pre-create state lacks. -/
theorem Kept.requestStep {a : Monitor} {q e c n i} (h : Kept a) (busy : a.active = some i) :
    Kept (RequestStep a q e c n) := by
  rcases h with bad | pre
  · exact .inl (invalidRule.requestStep bad)
  · rw [pre.idle] at busy; cases busy

set_option maxHeartbeats 4000000 in
/-- One observed edge keeps the pre-create state, or invalidates the monitor, unless it is
the creating open. -/
theorem Kept.observe {model : Model} {a : Monitor} {e : Edge} (h : Kept a) (no : ¬GoodCreate e) :
    Kept (observe model a e) := by
  unfold ProvableZdr.Spec.Gate.observe
  unfold Id.run
  repeat inv_have_step
  refine inv_bind_forIn _ _ _ _ h ?_ ?_
  · intro op b hb
    try simp only []
    repeat' split
    all_goals first | exact hb | (left; rfl) | exact hb.acceptBytes _ | skip
  · intro b hb
    inv_have_step
    split
    inv_have_step
    · intro r b hb
      refine inv_bind_forIn _ _ _ _ hb ?_ ?_
      · intro raw b' hb'
        exact hb'.feed (.nsm raw) (fun _ _ _ => by simp)
      · intro b hb
        repeat' (first
          | inv_have_step
          | inv_ite_step
          | inv_pure_step
          | (intro)
          | (split))
        all_goals first
          | (exact hb)
          | (left; rfl)
          | (exact hb.feed _ (fun _ _ _ => by simp))
          | (exact hb.requestStep (by assumption))
          | (exact hb.record rfl rfl rfl (by
              intro v; simp only [Bool.and_eq_true] at v; first | exact v | exact v.1 | exact v.1.1))
          | (exact Kept.fileStep hb (fun _ _ _ nr pos p1 p2 p3 => no ⟨_, _, by assumption,
              (by first | assumption | (simp only [bne_iff_ne, ne_eq, Decidable.not_not] at *; assumption)),
              nr, by assumption, pos, p1, p2, p3⟩))
          | (refine Kept.feed ?_ _ (fun _ _ _ => by simp)
             apply Kept.record (a := b) hb <;>
               first | rfl | (intro v; simp only [Bool.and_eq_true] at v; first | exact v.1 | exact v.1.1))
          | (refine Kept.feed ?_ _ (fun _ _ _ => by simp)
             apply Kept.record (a := Feed b .fatal) (hb.feed _ (fun _ _ _ => by simp)) <;>
               first | rfl | (intro v; simp only [Bool.and_eq_true] at v; first | exact v.1 | exact v.1.1))
          | skip
        all_goals exact ‹∀ r : PUnit, Kept ((_ : PUnit → Id Monitor) r)› ()
    · intro J hJ
      split
      · repeat inv_have_step
        exact hJ _ _ (hb.record rfl rfl rfl (by
          intro v; simp only [Bool.and_eq_true] at v; exact v.1.1))
      · exact hJ _ _ hb

end ProvableZdr.Gate.Proof.Files
