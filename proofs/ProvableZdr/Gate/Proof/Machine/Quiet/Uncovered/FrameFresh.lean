import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.FrameRawQuiet
import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.FrameTrack

/-! # No frame byte outstanding at a frame CALL

`frame_fresh`: when PID 1 arrives at a frame CALL, the cursor has no tail and the monitor has
counted no byte of the frame it sends. The history splits after the last send reset
(`FrameIdle.last_where`): the reset leaves the count zero (`FrameIdle.observe_reset`,
`FrameIdle.zero_entry`) and the stream on a record boundary (`FrameTrack.frame_boundary`), and the
edges after it carry no counted or session byte (`frame_raw_quiet`). Consumers: the wire cut at the
frame CALLs (`ParentFrameEvidence.lean`) and `ready_unreserved` (`ReadyUnreserved.lean`). -/

namespace ProvableZdr.Gate.Proof.QuietRest.ParentWire
open Spec Spec.Gate LinuxUser LinuxUserProofs

private theorem fresh_mon_snoc (g : List Edge) (e : Edge) :
    monAt installed (g ++ [e]) =
      {observe installed (monAt installed g) e with pos := (monAt installed g).pos + 1} := by
  rw [FrameIdle.monAt_append]; rfl

/-- The monitor is valid on every prefix. -/
private theorem fresh_valid_prefix {h s w} (inv : Invariant installed h s w) {g t} (split : h = g ++ t) :
    (monAt installed g).valid = true := by
  cases t with
  | nil => simpa [split] using inv.endpoint.monitor
  | cons y t' =>
    obtain ⟨w', inv'⟩ := inv.prefix g.length y (by simp [split])
    have take : h.take g.length = g := by simp [split]
    rw [take] at inv'
    exact inv'.endpoint.monitor

/-- At a frame CALL no frame byte is outstanding. -/
theorem frame_fresh {h s w i u es} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (hist : h ≠ []) (sel : Control.selected s) (run : Engine.step P s (.run i) = .next u es)
    (quiet : NoEmission h s (.run i) u es) (cut : CutArrival h s (.run i) u es w)
    (on : Control.selected u) (target : u.RIP.toNat ∈ ReleasePC.frameWrites) :
    w.tail = none ∧ (monAt installed h).sentBytes = 0 := by
  obtain ⟨f, next, phase, -, -⟩ := (cut inv.endpoint.memory).send on.1 target
  have prior : (monAt installed h).session.phase = .sending f next := by
    simpa only [quiet.2.2.2.2] using phase
  -- No prefix is terminal: a terminal phase stays terminal and the session sends at `h`.
  have live : ∀ g t, h = g ++ t → Launch.isTerminalPhase (monAt installed g).session.phase = false := by
    intro g t split
    cases hg : Launch.isTerminalPhase (monAt installed g).session.phase
    · rfl
    · have term := FrameIdle.terminal_suffix (m := installed) t hg
      rw [← split, prior] at term
      exact absurd term (by simp [Launch.isTerminalPhase])
  -- The last edge that completes a session write or enters a send.
  obtain ⟨pre, x, post, split, reset, later⟩ := FrameIdle.last_where
    (fun pre x => FrameIdle.Completes installed x ∨
      ¬ FrameIdle.Sends (monAt installed pre).session.phase) h (by
      obtain ⟨y, t, rfl⟩ : ∃ y t, h = y :: t := by
        cases h with
        | nil => exact (hist rfl).elim
        | cons y t => exact ⟨y, t, rfl⟩
      refine ⟨[], y, t, rfl, .inr ?_⟩
      rintro ⟨f', nx', eq⟩
      cases eq)
  have step : ∀ a y b, post = a ++ y :: b → ¬ FrameIdle.Completes installed y ∧
      FrameIdle.Sends (monAt installed (pre ++ x :: a)).session.phase := by
    intro a y b eq
    have no := later a y b eq
    simp only [not_or, Classical.not_not] at no
    exact no
  have split' : h = (pre ++ [x]) ++ post := by simp [split]
  have sending : ∀ a b, post = a ++ b →
      FrameIdle.Sends (monAt installed ((pre ++ [x]) ++ a)).session.phase := by
    intro a b eq
    cases b with
    | nil =>
      have whole : (pre ++ [x]) ++ a = h := by rw [split', eq, List.append_nil]
      rw [whole]
      exact ⟨f, next, prior⟩
    | cons y b' => simpa using (step a y b' eq).2
  have noSent : ∀ y ∈ post, ¬ FrameIdle.Completes installed y := by
    intro y mem
    obtain ⟨a, b, eq⟩ := List.append_of_mem mem
    exact (step a y b eq).1
  obtain ⟨raw, empty⟩ := frame_raw_quiet inv src sel run on target split' sending noSent
  -- The reset leaves the count zero.
  have zeroX : (monAt installed (pre ++ [x])).sentBytes = 0 := by
    rcases reset with done | ns
    · have v := fresh_valid_prefix inv split'
      have r := FrameIdle.observe_reset (a := monAt installed pre) done
      unfold FrameIdle.ResetOk at r
      rw [fresh_mon_snoc] at v ⊢
      exact r v
    · have idle := FrameIdle.idle_monAt installed pre ns (live pre (x :: post) split)
      rw [fresh_mon_snoc]
      exact FrameIdle.zero_entry x ns idle
  have zero : (monAt installed h).sentBytes = 0 := by
    rw [split']
    exact FrameIdle.zero_suffix post empty zeroX
  refine ⟨?_, zero⟩
  have bound := FrameTrack.frame_boundary inv src sel run on target split' sending zeroX
  have frames : framesAt installed h = framesAt installed (pre ++ [x]) := congrArg records raw
  cases hw : w.tail with
  | none => rfl
  | some g =>
    have tail : TailSource installed h (some g) := hw ▸ inv.endpoint.tail
    obtain ⟨lt, -⟩ := tail
    rw [frames, raw, ← bound] at lt
    exact (Nat.lt_irrefl _ lt).elim

end ProvableZdr.Gate.Proof.QuietRest.ParentWire
