import ProvableZdr.Gate.Proof.Sub.SealSite.ReplyFrame

/-! The monitor side of the reply plaintext.

Once the session holds a sealed reply and waits for its release time, the phase
`.waitingToReply keys i r f` changes only on an edge where PID 1 completes one of five calls:
`read` (0), `open` (2), `wait4` (61), `kill` (62) or `clock_nanosleep` (230). `observe_waiting`
is this fact for one edge, without any validity premise; `waiting_along` is its closure over a
history. The gate's path from the end of the collection to the seal call completes only `close`
(3), so the frame the session holds at the seal call is the one it sealed when the collection
ended. This file does not import the "kept since" engine. -/
namespace ProvableZdr.Gate.Proof.Sub.SealSite.Plain
open ProvableZdr.Spec ProvableZdr.Spec.Gate LinuxUser LinuxUserPrelude
open ProvableZdr.Gate.Contracts.Attempt
open ProvableZdr.Gate.Contracts.Reply (feed_eff gen_bind_forIn)
open ProvableZdr.Gate.Proof.Sub.SealSite.ReplyFrame (accept_shape)

set_option quotPrecheck false
local notation "ModifyAttempt" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.modifyAttempt
local notation "Feed" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.feed
local notation "RequestStep" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.requestStep
local notation "FileStep" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.fileStep
local notation "Advance" => privconst% ProvableZdr.Spec.Gate.Session ProvableZdr.Spec.Gate.advance
local notation "Reading" => privconst% ProvableZdr.Spec.Gate.Session ProvableZdr.Spec.Gate.reading

/-- The session holds the sealed reply `f` and waits for its release time. -/
def W (keys : Keys) (i r : Nat) (f : Frame) (b : Monitor) : Prop :=
  b.session.phase = .waitingToReply keys i r f

/-- The numbers of the PID-1 calls whose completion can move a waiting session. -/
def Quiet (nr : Nat) : Prop := nr ≠ 0 ∧ nr ≠ 2 ∧ nr ≠ 61 ∧ nr ≠ 62 ∧ nr ≠ 230

/-- The inputs that leave a waiting session where it is. -/
def Stays : Input → Prop
  | .clockError | .waitError | .wake _ | .eof | .fatal => False
  | _ => True

variable {keys : Keys} {i r : Nat} {f : Frame}

theorem step_waiting {s : Session} {input : Input} (h : s.phase = .waitingToReply keys i r f)
    (st : Stays input) : (step s input).phase = .waitingToReply keys i r f := by
  have adv : (Advance s input).phase = .waitingToReply keys i r f := by
    rw [advance_def, h]
    cases input
    all_goals first
      | exact st.elim
      | exact h
      | (dsimp only; first | done | exact h)
  rw [step_eq_advance s input (by rw [adv, reading_def])]
  exact adv

theorem W.congr {b b' : Monitor} (h : W keys i r f b) (s : b'.session = b.session) : W keys i r f b' := by
  unfold W at *
  rw [s]
  exact h

theorem W.modify {b : Monitor} (h : W keys i r f b) (g : Attempt → Attempt) :
    W keys i r f (ModifyAttempt b g) :=
  h.congr (modifyAttempt_session b g)

theorem W.feed {b : Monitor} {input : Input} (h : W keys i r f b) (st : Stays input) :
    W keys i r f (Feed b input) := by
  unfold W
  rw [(feed_eff b input).1]
  exact step_waiting h st

theorem W.accept {b : Monitor} (h : W keys i r f b) (bs : ByteArray) : W keys i r f (acceptBytes b bs) :=
  h.congr (accept_shape b bs).1

theorem W.requestStep {b : Monitor} {q : Attempt} {e : Edge} {c : Call} {n : Int}
    (h : W keys i r f b) (qn : Quiet c.nr) : W keys i r f (RequestStep b q e c n) := by
  have ph : b.session.phase = .waitingToReply keys i r f := h
  obtain ⟨q0, q2, q61, q62, q230⟩ := qn
  rw [requestStep_def]
  generalize requestDeadlines = rd
  dsimp only [Id.run]
  simp only [ph]
  repeat' split
  all_goals first
    | exact h
    | exact h.congr rfl
    | exact h.modify _
    | (exfalso; omega)
    | (exfalso; simp_all; done)
    | skip
  all_goals fail "leaf"

theorem W.fileStep {b : Monitor} {e : Edge} {c : Call} {n : Int} (h : W keys i r f b) :
    W keys i r f (FileStep b e c n) := by
  have ph : b.session.phase = .waitingToReply keys i r f := h
  rw [fileStep_def]
  simp only [Id.run, ph]
  exact h

set_option maxHeartbeats 4000000 in
/-- One edge on which PID 1 completes no call that moves a waiting session. -/
theorem observe_waiting {model : Model} {a : Monitor} {e : Edge} (h : W keys i r f a)
    (quiet : ∀ c, e.call = some c → c.tid = pid1 → Quiet c.nr) : W keys i r f (observe model a e) := by
  unfold ProvableZdr.Spec.Gate.observe
  unfold Id.run
  repeat inv_have_step
  refine gen_bind_forIn (Q := W keys i r f) _ _ _ _ h ?_ ?_
  · intro op b hb
    try simp only []
    repeat' split
    all_goals first
      | exact hb
      | exact hb.congr rfl
      | exact hb.accept _
  · intro b hb
    inv_have_step
    split
    gen_jp_step (W keys i r f)
    · intro x b hb
      refine gen_bind_forIn (Q := W keys i r f) _ _ _ _ hb ?_ ?_
      · intro raw b' hb'
        exact W.feed (input := .nsm raw) hb' trivial
      · intro b hb
        repeat' (first
          | gen_jp_step (W keys i r f)
          | inv_have_step
          | inv_ite_step
          | inv_pure_step
          | (intro)
          | (split))
        all_goals first
          | exact hb
          | exact hb.congr rfl
          | exact hb.feed trivial
          | exact hb.fileStep
          | exact hb.requestStep (quiet _ ‹_› (by simpa using ‹¬(_ != pid1) = true›))
          | (exfalso
             have qn := quiet _ ‹_› (by simpa using ‹¬(_ != pid1) = true›)
             obtain ⟨q0, q2, q61, q62, q230⟩ := qn
             simp_all
             done)
          | (exfalso; unfold W at hb; simp_all; done)
          | (apply_assumption; done)
          | skip
        all_goals fail "leaf"
    · intro J hJ
      split
      · repeat inv_have_step
        exact hJ _ _ (hb.congr rfl)
      · exact hJ _ _ hb

theorem monAt_snoc_session (h : List Edge) (e : Edge) :
    (monAt Proof.installed (h ++ [e])).session = (observe Proof.installed (monAt Proof.installed h) e).session := by
  simp [monAt, monitor, List.foldl_append]

/-- A waiting session stays where it is along edges on which PID 1 completes no moving call. -/
theorem waiting_along : ∀ (rest h1 : List Edge), W keys i r f (monAt Proof.installed h1) →
    (∀ x ∈ rest, ∀ c, x.call = some c → c.tid = pid1 → Quiet c.nr) →
    W keys i r f (monAt Proof.installed (h1 ++ rest))
  | [], h1, w, _ => by simpa using w
  | x :: rest, h1, w, q => by
    have one : W keys i r f (monAt Proof.installed (h1 ++ [x])) := by
      unfold W
      rw [monAt_snoc_session]
      exact observe_waiting w (q x (by simp))
    have all := waiting_along rest (h1 ++ [x]) one (fun y m => q y (by simp [m]))
    simpa using all

end ProvableZdr.Gate.Proof.Sub.SealSite.Plain
