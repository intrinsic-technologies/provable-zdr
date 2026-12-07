import ProvableZdr.Gate.Proof.Files.ModelChunks
import ProvableZdr.Gate.Proof.Files.ModelCreatedMonitor
import ProvableZdr.Gate.Contracts.Reply.ObserveShape

/-! # The bytes the monitor accounts for in inode 7

`stored m` is what inode 7 must hold at the monitor state `m`. A handler that feeds no
successful file result keeps it (`Gen`, `stored_gen`); the accounting facts `Acct` hold on
every valid history. -/

namespace ProvableZdr.Gate.Proof.Files
open Spec Spec.Gate LinuxUser LinuxUserPrelude
open ProvableZdr.Gate.Contracts.Attempt (feed_def fileStep_def requestStep_def modifyAttempt_def
  modifyAttempt_session)
open ProvableZdr.Gate.Contracts.Attempt (inv_forIn inv_bind_forIn)
open ProvableZdr.Gate.Contracts.Reply (Cls cls Pushed feed_eff modifyAttempt_size acceptBytes_keep
  gen_bind_forIn gen_have_jp1)

set_option quotPrecheck false
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false
local notation "ModifyAttempt" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.modifyAttempt
local notation "Feed" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.feed
local notation "RequestStep" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.requestStep
local notation "FileStep" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.fileStep

/-- The bytes inode 7 holds at a monitor state: every requested chunk, except that while a
chunk is being written only the first `fileBytes` bytes of the last one. -/
def stored (m : Monitor) : List UInt8 :=
  match cls m.session.phase with
  | .writing .. =>
    (writtenChunks m.session).dropLast.flatMap (·.toList) ++
      ((writtenChunks m.session).getLast?.getD .empty).toList.take m.fileBytes
  | _ => modelBytes m.session

/-- The phase classes in which the monitor accounts for the bytes of inode 7. -/
def Tracked : Cls → Prop
  | .weights .. | .writing .. | .ready .. | .serving .. => True
  | _ => False

/-- What the monitor lets a PID 1 call do without accounting for new bytes: a truncating
open has not returned, and a write to inode 7 has not returned or was interrupted. -/
def QuietWriter (e : Edge) : Prop :=
  ∀ c, e.call = some c → c.tid = pid1 →
    (c.nr = 2 → c.args.arg2 = 0x80201 → c.result = none) ∧
    (c.nr = 1 → ∀ f, e.callFile c = some f → f.target = .file 7 →
      c.result = none ∨ c.result = some (-4))

/-! ## Field effects of the handlers -/

theorem modifyAttempt_fileBytes (a : Monitor) (f : Attempt → Attempt) :
    (ModifyAttempt a f).fileBytes = a.fileBytes := by
  rw [modifyAttempt_def]; split <;> rfl

theorem modifyAttempt_valid (a : Monitor) (f : Attempt → Attempt) :
    (ModifyAttempt a f).valid = a.valid := by
  rw [modifyAttempt_def]; split <;> rfl

theorem feed_fileBytes (a : Monitor) (input : Input) : (Feed a input).fileBytes = a.fileBytes := by
  rw [feed_def]
  dsimp only [Id.run]
  repeat' split
  all_goals simp_all [pure, modifyAttempt_fileBytes]

theorem feed_valid (a : Monitor) (input : Input) (valid : (Feed a input).valid = true) :
    a.valid = true := by
  revert valid
  rw [feed_def]
  dsimp only [Id.run]
  repeat' split
  all_goals simp_all [pure, modifyAttempt_valid]

theorem accept_fileBytes (a : Monitor) (bs : ByteArray) : (acceptBytes a bs).fileBytes = a.fileBytes := by
  unfold acceptBytes
  dsimp only [Id.run]
  repeat' split
  all_goals simp [modifyAttempt_fileBytes, pure]

theorem accept_valid (a : Monitor) (bs : ByteArray) (valid : (acceptBytes a bs).valid = true) :
    a.valid = true := by
  revert valid
  unfold acceptBytes
  dsimp only [Id.run]
  repeat' split
  all_goals simp_all [modifyAttempt_valid, pure]

/-! ## Handlers without a successful file result -/

/-- One handler result: the file count is kept, validity is not regained, and the session
takes at most one input, which is not a successful file result. -/
def Eff (b x : Monitor) : Prop :=
  x.fileBytes = b.fileBytes ∧ (x.valid = true → b.valid = true) ∧
    ((x.session = b.session ∧ x.attempts.size = b.attempts.size) ∨
      ∃ input, input ≠ .fileResult true ∧ x.session = step b.session input ∧
        Pushed b (step b.session input) x)

theorem Eff.refl (b : Monitor) : Eff b b := ⟨rfl, id, .inl ⟨rfl, rfl⟩⟩

theorem Eff.keep {b x : Monitor} (session : x.session = b.session)
    (attempts : x.attempts.size = b.attempts.size) (fileBytes : x.fileBytes = b.fileBytes)
    (valid : x.valid = true → b.valid = true) : Eff b x :=
  ⟨fileBytes, valid, .inl ⟨session, attempts⟩⟩

theorem Eff.feed {b b' : Monitor} (session : b'.session = b.session)
    (attempts : b'.attempts.size = b.attempts.size) (fileBytes : b'.fileBytes = b.fileBytes)
    (valid : b'.valid = true → b.valid = true) (input : Input) (generic : input ≠ .fileResult true) :
    Eff b (Feed b' input) := by
  obtain ⟨hs, hp⟩ := feed_eff b' input
  refine ⟨(feed_fileBytes b' input).trans fileBytes, fun v => valid (feed_valid b' input v),
    .inr ⟨input, generic, by rw [hs, session], ?_⟩⟩
  rw [session] at hp
  unfold Pushed at *
  rw [attempts] at hp
  exact hp

/-- Monitor evolution along handlers that feed no successful file result. -/
def Gen (a b : Monitor) : Prop :=
  b.valid = false ∨ (GenS a.session b.session ∧ b.fileBytes = a.fileBytes ∧
    (b.attempts.size = a.attempts.size ∨ stage b.session = .loaded ∨ stage b.session = .done))

theorem Gen.refl (a : Monitor) : Gen a a := .inr ⟨GenS.refl _, rfl, .inl rfl⟩

private theorem late_keep {s t : Session} (g : GenS s t) (late : stage s = .loaded ∨ stage s = .done) :
    stage t = .loaded ∨ stage t = .done := by
  rcases g with done | ⟨same, _⟩ | ⟨j, plain, from_, _⟩
  · exact .inr done
  · rw [same]; exact late
  · rcases late with l | l <;> rw [l] at from_ <;> cases from_

theorem Gen.eff {a b x : Monitor} (h : Gen a b) (e : Eff b x) : Gen a x := by
  cases ok : x.valid with
  | false => exact .inl ok
  | true =>
    obtain ⟨fb, valid, sess⟩ := e
    rcases h with bad | ⟨gs, fba, att⟩
    · rw [valid ok] at bad; cases bad
    · right
      rcases sess with ⟨same, size⟩ | ⟨input, generic, stepped, pushed⟩
      · exact ⟨same ▸ gs, fb.trans fba, by rw [size, same]; exact att⟩
      · have one : GenS b.session x.session := stepped ▸ step_gen b.session input generic
        refine ⟨gs.trans one, fb.trans fba, ?_⟩
        rcases pushed with size | ⟨_, keys, phase⟩
        · rcases att with eq | late
          · exact .inl (size.trans eq)
          · exact .inr (late_keep one late)
        · right; left
          show Stage.of (cls x.session.phase) = .loaded
          rw [stepped, phase]; rfl

/-! ## The accounting facts -/

/-- Chunk and attempt accounting by stage. -/
structure Acct (m : Monitor) : Prop where
  pre : stage m.session = .pre → writtenChunks m.session = [] ∧ m.attempts.size = 0
  weights : ∀ j, stage m.session = .weights j →
    ((writtenChunks m.session).flatMap (·.toList)).length = j * chunkSize 0 ∧ m.fileBytes = 0 ∧
      m.attempts.size = 0
  writing : ∀ j, stage m.session = .writing j → ∃ init last,
    writtenChunks m.session = init ++ [last] ∧ (init.flatMap (·.toList)).length = j * chunkSize 0 ∧
      last.size = chunkSize j ∧ m.fileBytes ≤ last.size ∧ m.attempts.size = 0

/-- `stored` by stage. -/
def storedOf (st : Stage) (chunks : List ByteArray) (fileBytes : Nat) : List UInt8 :=
  match st with
  | .writing _ => chunks.dropLast.flatMap (·.toList) ++ (chunks.getLast?.getD .empty).toList.take fileBytes
  | _ => chunks.flatMap (·.toList)

theorem stored_eq (m : Monitor) :
    stored m = storedOf (stage m.session) (writtenChunks m.session) m.fileBytes := by
  unfold stored storedOf stage modelBytes
  cases cls m.session.phase <;> rfl

theorem tracked_iff (c : Cls) :
    Tracked c ↔ (∃ j, Stage.of c = .weights j) ∨ (∃ j, Stage.of c = .writing j) ∨ Stage.of c = .loaded := by
  cases c <;> simp [Tracked, Stage.of]

/-- A valid generic evolution keeps the accounting facts and the accounted bytes. -/
theorem stored_gen {a b : Monitor} (acct : Acct a) (h : Gen a b) (valid : b.valid = true) :
    Acct b ∧ (Tracked (cls b.session.phase) →
      Tracked (cls a.session.phase) ∧ stored b = stored a) := by
  rcases h with bad | ⟨gs, fb, att⟩
  · rw [valid] at bad; cases bad
  have early : (stage b.session = .pre ∨ (∃ j, stage b.session = .weights j) ∨
      ∃ j, stage b.session = .writing j) → b.attempts.size = a.attempts.size := by
    intro stg
    rcases att with eq | l | l
    · exact eq
    all_goals (rcases stg with p | ⟨j, p⟩ | ⟨j, p⟩ <;> rw [l] at p <;> cases p)
  rcases gs with done | ⟨same, chunks⟩ | ⟨j, plain, from_, to, chunks, size⟩
  · refine ⟨⟨fun p => ?_, fun j p => ?_, fun j p => ?_⟩, fun t => ?_⟩
    · rw [done] at p; cases p
    · rw [done] at p; cases p
    · rw [done] at p; cases p
    · rcases (tracked_iff _).mp t with ⟨j, p⟩ | ⟨j, p⟩ | p <;> (change stage b.session = _ at p) <;>
        rw [done] at p <;> cases p
  · refine ⟨⟨fun p => ?_, fun j p => ?_, fun j p => ?_⟩, fun t => ⟨?_, ?_⟩⟩
    · rw [chunks, early (.inl p)]; exact acct.pre (same ▸ p)
    · rw [chunks, fb, early (.inr (.inl ⟨j, p⟩))]; exact acct.weights j (same ▸ p)
    · rw [chunks, fb, early (.inr (.inr ⟨j, p⟩))]; exact acct.writing j (same ▸ p)
    · rw [tracked_iff] at t ⊢
      change (∃ j, stage b.session = _) ∨ (∃ j, stage b.session = _) ∨ stage b.session = _ at t
      rw [same] at t; exact t
    · rw [stored_eq, stored_eq, same, chunks, fb]
  · obtain ⟨len, zero, noAtt⟩ := acct.weights j from_
    refine ⟨⟨fun p => ?_, fun i p => ?_, fun i p => ?_⟩, fun _ => ⟨?_, ?_⟩⟩
    · rw [to] at p; cases p
    · rw [to] at p; cases p
    · rw [to] at p; cases p
      exact ⟨_, plain, chunks, len, size, by rw [fb, zero]; exact Nat.zero_le _,
        (early (.inr (.inr ⟨_, to⟩))).trans noAtt⟩
    · rw [tracked_iff]; exact .inl ⟨j, from_⟩
    · rw [stored_eq, stored_eq, to, from_, chunks, fb, zero]
      simp [storedOf]

/-! ## One observed edge -/

theorem Gen.invalid {a x : Monitor} (bad : x.valid = false) : Gen a x := .inl bad

local macro "eff_leaf" : tactic => `(tactic| first
  | exact Eff.refl _
  | exact Eff.keep rfl rfl rfl (fun v => Bool.noConfusion v)
  | exact Eff.keep (modifyAttempt_session _ _) (modifyAttempt_size _ _) (modifyAttempt_fileBytes _ _)
      (fun v => (modifyAttempt_valid _ _).symm.trans v)
  | (apply Eff.feed <;> first
      | rfl
      | exact modifyAttempt_session _ _ | exact modifyAttempt_size _ _
      | exact modifyAttempt_fileBytes _ _
      | exact id
      | exact fun v => (modifyAttempt_valid _ _).symm.trans v
      | (simp [modifyAttempt_session, modifyAttempt_size, modifyAttempt_fileBytes]; done)
      | (intro h; cases h)))

/-- The request handlers feed no file result. -/
theorem requestStep_eff (b : Monitor) (q : Attempt) (e : Edge) (c : Call) (n : Int) :
    Eff b (RequestStep b q e c n) := by
  rw [requestStep_def]
  generalize requestDeadlines = rd
  dsimp only [Id.run]
  repeat' split
  all_goals eff_leaf

/-- The edge's effect: generic, or the file handler after a generic prefix. -/
def Out (a : Monitor) (e : Edge) (x : Monitor) : Prop :=
  Gen a x ∨ ∃ next c n, Gen a next ∧ e.call = some c ∧ c.tid = pid1 ∧ c.result = some n ∧
    x = FileStep next e c n

set_option maxHeartbeats 4000000 in
theorem observe_out (a : Monitor) (e : Edge) : Out a e (observe installed a e) := by
  unfold ProvableZdr.Spec.Gate.observe
  unfold Id.run
  repeat inv_have_step
  refine gen_bind_forIn (Q := Gen a) _ _ _ _ (Gen.refl a) ?_ ?_
  · intro op b hb
    try simp only []
    repeat' split
    all_goals first
      | exact hb
      | exact Gen.invalid rfl
      | exact hb.eff (Eff.keep (acceptBytes_keep b _).1 (acceptBytes_keep b _).2 (accept_fileBytes _ _)
          (accept_valid _ _))
  · intro b hb
    inv_have_step
    split
    gen_jp_step (Gen a)
    · intro r b hb
      refine gen_bind_forIn (Q := Gen a) _ _ _ _ hb ?_ ?_
      · intro raw b' hb'
        exact hb'.eff (Eff.feed rfl rfl rfl id (.nsm raw) (by intro h; cases h))
      · intro b hb
        repeat' (first
          | gen_jp_step (Gen a)
          | inv_have_step
          | inv_ite_step
          | inv_pure_step
          | (intro)
          | (split))
        all_goals first
          | exact .inl hb
          | exact .inl (Gen.invalid rfl)
          | exact .inl (hb.eff (requestStep_eff _ _ _ _ _))
          | exact .inr ⟨_, _, _, hb, by assumption,
              (by first | assumption | (simp only [bne_iff_ne, ne_eq, Decidable.not_not] at *; assumption)),
              by assumption, rfl⟩
          | exact .inl (hb.eff (Eff.keep rfl rfl rfl (fun v => by
              simp only [Bool.and_eq_true] at v; first | exact v | exact v.1 | exact v.1.1)))
          | exact .inl (hb.eff (Eff.feed rfl rfl rfl id _ (by intro h; cases h)))
          | (left
             refine hb.eff ?_
             apply Eff.feed <;> first
               | rfl
               | (intro h; cases h)
               | (intro v; simp only [Bool.and_eq_true] at v; first | exact v.1 | exact v.1.1))
          | (left
             refine (hb.eff (Eff.feed rfl rfl rfl id .fatal (by intro h; cases h))).eff ?_
             apply Eff.feed <;> first
               | rfl
               | (intro h; cases h)
               | (intro v; simp only [Bool.and_eq_true] at v; first | exact v.1 | exact v.1.1))
          | exact ‹∀ r : PUnit, Out a e ((_ : PUnit → Id Monitor) r)› ()
    · intro J hJ
      split
      · repeat inv_have_step
        exact hJ _ _ (hb.eff (Eff.keep rfl rfl rfl (fun v => by
          simp only [Bool.and_eq_true] at v; exact v.1.1)))
      · exact hJ _ _ hb

end ProvableZdr.Gate.Proof.Files
