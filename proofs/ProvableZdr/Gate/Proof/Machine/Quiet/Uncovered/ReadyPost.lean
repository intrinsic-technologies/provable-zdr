import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.FrameIdle

/-! # Past READY

`Past p`: the session phase `p` lies past READY's send: it serves a request, waits to reply,
sends a frame other than READY back to serving or to the pause, or is terminal. No session step
leaves it (`past_step`, given the provenance `Prov` of the frame a reply wait holds), so no
monitor step does (`past_keeps`, `past_suffix`). A completed READY send enters it
(`past_sent`). `ReadyUnreserved.lean` reads it on the frames the session has sent. -/

namespace ProvableZdr.Gate.Proof.QuietRest.ParentWire.ReadyPost
open Spec Spec.Gate
open Pid1Entries.Reply (Prov SendProv prov_step sealReady_kind)
open Contracts.Attempt (advance_def pause_def emit_def sendFrame_def reading_def sealBeforeSleep_def
  noChild_def sealRep_kind)
open Contracts.Reply (dispatch_ready step_cases)
open Launch (isTerminalPhase)

set_option quotPrecheck false
local notation "Adv" => privconst% ProvableZdr.Spec.Gate.Session ProvableZdr.Spec.Gate.advance
local notation "Reading" => privconst% ProvableZdr.Spec.Gate.Session ProvableZdr.Spec.Gate.reading

/-- The phases past READY's send. -/
def Past : Phase → Prop
  | .ready .. | .starting .. | .forking .. | .waitingToKill .. | .collecting ..
  | .waitingToReply .. => True
  | .truncating | .retryTruncate | .paused => True
  | .sending f nx => f.kind ≠ 0x85 ∧ (nx = .paused ∨ ∃ k j, nx = .ready k j)
  | _ => False

theorem past_fail_ready (k : Keys) (j : Nat) : Past (.sending fail (.ready k j)) :=
  ⟨by decide, .inr ⟨k, j, rfl⟩⟩

set_option maxHeartbeats 4000000 in
/-- `advance` keeps a phase past READY. -/
theorem adv_past {s : Session} {input : Input} (prov : Prov s.phase) (old : Past s.phase) :
    Past (Adv s input).phase := by
  revert prov old
  rw [advance_def]
  cases hp : s.phase <;> cases input <;> intro prov old <;>
    simp only [pause_def, emit_def, sendFrame_def, sealBeforeSleep_def, noChild_def, hp] at old prov ⊢
  all_goals (repeat' split)
  all_goals (try rw [hp])
  all_goals (try reply_phase_eqs)
  all_goals first
    | exact True.intro
    | exact old
    | exact old.elim
    | (obtain ⟨_, ⟨rfl⟩ | ⟨_, _, rfl⟩⟩ := old <;> first | exact True.intro | contradiction)
    | (obtain ⟨plain, hs⟩ := prov
       exact ⟨by rw [sealRep_kind hs]; decide, by first | exact .inl rfl | exact .inr ⟨_, _, rfl⟩⟩)

/-- A step whose `advance` lands past READY stays there: a reading phase past READY is `.ready`,
and its dispatch serves, sends FAIL back to it, or ends. -/
theorem step_of_adv {s : Session} {input : Input} (adv : Past (Adv s input).phase) :
    Past (step s input).phase := by
  rcases step_cases s input with e | e | ⟨f, rest, rd, e⟩
  · rw [e]; exact adv
  · rw [e]; exact True.intro
  · rw [e]
    have rd' : Reading ({Adv s input with pending := rest} : Session).phase = true := rd
    cases hq : (Adv s input).phase with
    | ready keys i =>
      rw [dispatch_ready (t := {Adv s input with pending := rest}) hq f]
      split
      · split
        · exact past_fail_ready keys i
        · exact True.intro
      · split
        · exact True.intro
        · exact past_fail_ready keys i
    | _ => rw [hq] at adv rd'; first | exact (adv : False).elim | simp [reading_def] at rd'

/-- No session step leaves a phase past READY. -/
theorem step_past {s : Session} {input : Input} (prov : Prov s.phase) (old : Past s.phase) :
    Past (step s input).phase :=
  step_of_adv (adv_past prov old)

/-- Completing the READY send (or a reply's) lands past READY. -/
theorem past_sent {s : Session} {f nx} (hp : s.phase = .sending f nx) (prov : SendProv f nx)
    (sealed : f.kind = 0x85 ∨ f.kind = 0x82) : Past (step s (.sent true)).phase := by
  rcases prov with ⟨rfl, -⟩ | ⟨k81, -⟩ | ⟨keys, -, rfl⟩ | ⟨keys, i, plain, hs, rfl⟩
  · rcases sealed with k | k <;> exact absurd k (by decide)
  · rw [k81] at sealed; rcases sealed with k | k <;> exact absurd k (by decide)
  · apply step_of_adv
    rw [advance_def]
    simp only [hp]
    first | exact True.intro | (split <;> exact True.intro)
  · apply step_past (by rw [hp]; exact Or.inr (Or.inr (Or.inr ⟨keys, i, plain, hs, rfl⟩)))
    rw [hp]
    refine ⟨by rw [sealRep_kind hs]; decide, ?_⟩
    split
    · exact .inl rfl
    · exact .inr ⟨keys, i+1, rfl⟩

/-! ## The monitor -/

/-- Provenance and past READY: what every monitor step keeps. -/
def PastProv (a : Monitor) : Prop := Prov a.session.phase ∧ Past a.session.phase

theorem past_keeps : FrameIdle.Keeps PastProv where
  congr {a b} h ses _ := by unfold PastProv at *; rw [ses]; exact h
  feed {a} i h := by
    unfold PastProv at *
    rw [FrameIdle.feed_session]
    exact ⟨prov_step h.1, step_past h.1 h.2⟩

/-- A monitor past READY stays past READY. -/
theorem past_suffix {g : List Edge} (t : List Edge)
    (past : Past (monAt installed g).session.phase) :
    Past (monAt installed (g ++ t)).session.phase :=
  (past_keeps.suffix (m := installed) t
    (fun _ _ _ _ _ _ b hb => by unfold PastProv at *; rw [FrameIdle.accept_session]; exact hb)
    ⟨Pid1Entries.Reply.prov_monAt g, past⟩).2

end ProvableZdr.Gate.Proof.QuietRest.ParentWire.ReadyPost
