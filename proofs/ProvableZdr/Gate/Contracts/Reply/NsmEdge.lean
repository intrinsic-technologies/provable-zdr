import ProvableZdr.Gate.Contracts.Reply.ObserveShape

/-! On an edge carrying an NSM reply (an ioctl on the NSM device), the
session takes exactly that one reply, and nothing from the call. -/
namespace ProvableZdr.Gate.Contracts.Reply
open Spec Spec.Gate LinuxUser
open ProvableZdr.Gate.Proof (installed)
open ProvableZdr.Gate.Contracts.Attempt (requestStep_def fileStep_def modifyAttempt_session inv_forIn)

set_option quotPrecheck false
local notation "Feed" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.feed
local notation "RequestStep" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.requestStep
local notation "FileStep" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.fileStep

theorem nsm_reply_facts {e : Edge} (h : (installed.nsm.observe e).2 ≠ []) :
    ∃ raw, (installed.nsm.observe e).2 = [raw] ∧ (installed.nsm.observe e).1 ≠ [] ∧
      ∃ answers c f, e.decision = .reply answers ∧ e.call = some c ∧ c.tid = pid1 ∧ c.nr = 16 ∧
        c.result = some 0 ∧ e.callFile c = some f ∧ (f.target == .driver (.nsm 2)) = true := by
  unfold installed nsmAPI at h ⊢
  dsimp only [Option.get] at h ⊢
  simp only [Option.toList] at h ⊢
  split at h
  · exact absurd rfl h
  · rename_i raw heq

    refine ⟨raw, rfl, ?_⟩
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, guard] at heq
    obtain ⟨_, g1, rest⟩ := heq
    split at g1
    · rename_i reqsOk
      refine ⟨?_, ?_⟩
      · simpa using reqsOk
      · split at rest
        · rename_i answers dec
          simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at rest
          obtain ⟨c, hc, _, g2, f, hf, _, g3, _⟩ := rest
          split at g2 <;> try contradiction
          split at g3 <;> try contradiction
          rename_i ok2 ok3
          simp only [Bool.and_eq_true, beq_iff_eq] at ok2 ok3
          exact ⟨answers, c, f, dec, hc, ok2.1.1.1, ok2.1.1.2, ok2.2, hf, ok3⟩
        · simp at rest
    · cases g1

theorem requestStep_16 {b q e c n} (h : c.nr = 16) : RequestStep b q e c n = b := by
  rw [requestStep_def]; simp only [h]; rfl

theorem fileStep_device {b e c n f} (h : c.nr = 16) (hf : e.callFile c = some f)
    (target : (f.target == .driver (.nsm 2)) = true) : FileStep b e c n = b := by
  rw [fileStep_def]
  simp only [Id.run]
  split
  · simp [h, pure]
  · simp only [hf]
    have : (f.target != OpenTarget.file 7) = true := by
      cases ht : f.target <;> rw [ht] at target <;> first | rfl | nomatch target
    simp [this, pure]
  · rfl

/-- After the reply: one NSM step, and the pushes it allows. -/
def AfterNsm (a : Monitor) (raw : ByteArray) (x : Monitor) : Prop :=
  x.session = step a.session (.nsm raw) ∧ Pushed a (step a.session (.nsm raw)) x

theorem AfterNsm.keep {a raw b x} (hb : AfterNsm a raw b) (s : x.session = b.session)
    (z : x.attempts.size = b.attempts.size) : AfterNsm a raw x := by
  obtain ⟨hs, hp⟩ := hb
  refine ⟨s.trans hs, ?_⟩
  unfold Pushed at *; rw [z]; exact hp

theorem AfterNsm.requestStep {a raw b q e c n} (hb : AfterNsm a raw b) (h : c.nr = 16) :
    AfterNsm a raw (RequestStep b q e c n) := by rw [requestStep_16 h]; exact hb

theorem AfterNsm.fileStep {a raw b e c n f} (hb : AfterNsm a raw b) (h : c.nr = 16) (hf : e.callFile c = some f)
    (target : (f.target == .driver (.nsm 2)) = true) : AfterNsm a raw (FileStep b e c n) := by
  rw [fileStep_device h hf target]; exact hb

theorem bind_forIn_one {Q0 Q1 P : Monitor → Prop} {α : Type} (x : α) (init : Monitor)
    (body : α → Monitor → Id (ForInStep Monitor)) (k : Monitor → Id Monitor) (h0 : Q0 init)
    (hb : ∀ b, Q0 b → Q1 (ForInStep.value (body x b))) (hk : ∀ b, Q1 b → P (k b)) :
    P (bind (forIn [x] init body) k) := by
  apply hk
  rw [List.forIn_cons]
  have hx := hb init h0
  revert hx
  generalize body x init = r
  intro hx
  cases r with
  | done b => exact hx
  | yield b => exact hx

/-- The monitor's session after an NSM-reply edge is one step on that reply. -/
theorem observe_nsm_edge (a : Monitor) (e : Edge) (hr : (installed.nsm.observe e).2 ≠ []) :
    ∃ raw, (installed.nsm.observe e).2 = [raw] ∧ AfterNsm a raw (observe installed a e) := by
  obtain ⟨raw, one, _, answers, c0, f0, dec, hc0, tid0, nr0, res0, hf0, target0⟩ := nsm_reply_facts hr
  refine ⟨raw, one, ?_⟩
  let Pre0 : Monitor → Prop := fun b => b.session = a.session ∧ b.attempts.size = a.attempts.size
  have pre0 : Pre0 a := ⟨rfl, rfl⟩
  unfold ProvableZdr.Spec.Gate.observe
  unfold Id.run
  repeat inv_have_step
  refine gen_bind_forIn (Q := Pre0) _ _ _ _ pre0 ?_ ?_
  · intro op b hb
    try simp only []
    repeat' split
    all_goals first
      | exact hb
      | exact ⟨hb.1, hb.2⟩
      | exact ⟨(acceptBytes_keep b _).1.trans hb.1, (acceptBytes_keep b _).2.trans hb.2⟩
  · intro b hb
    inv_have_step
    split
    gen_jp_step Pre0
    · intro r b hb
      have rep := (congrArg Prod.snd ‹installed.nsm.observe e = _›).symm.trans one
      dsimp only at rep
      rw [rep]
      refine bind_forIn_one (Q0 := Pre0) (Q1 := AfterNsm a raw) raw b _ _ hb ?_ ?_
      · intro b' hb'
        obtain ⟨fs, fp⟩ := feed_eff b' (.nsm raw)
        rw [hb'.1] at fs fp
        refine ⟨fs, ?_⟩
        unfold Pushed at *; rw [← hb'.2]; exact fp
      intro b1 hb1
      repeat' (first
        | inv_have_step
        | inv_ite_step
        | inv_pure_step
        | (intro)
        | (split))
      all_goals first
        | exact hb1.keep rfl rfl
        | exact hb1.keep (modifyAttempt_session _ _) (modifyAttempt_size _ _)
        | exact (‹∀ r : PUnit, AfterNsm a raw _› _)
        | (apply AfterNsm.requestStep (by assumption); simp_all; done)
        | (apply AfterNsm.fileStep (by assumption) (f := f0) <;> simp_all)
        | (exfalso; simp_all; done)
        | skip
      all_goals fail "leaf"
    · intro J hJ
      split
      · repeat inv_have_step
        exact hJ _ _ ⟨hb.1, hb.2⟩
      · exact hJ _ _ hb

end ProvableZdr.Gate.Contracts.Reply
