import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.FrameFresh
import ProvableZdr.Gate.Proof.Machine.Cut.CursorUnique

/-! # READY is not reserved before it is sent

`ready_unreserved`: at a frame CALL where the session sends a frame before READY (the document,
or a FAIL back to a phase before READY) or READY itself, the cursor has not reserved READY and the
reply counter is 0.

The cursor's `(ready, next)` is the end of the nonce schedule of the planned frames
(`Invariant.ledger`). At a frame CALL the cursor has no tail and the monitor has counted no byte
(`frame_fresh`), so the planned frames are the complete ones. A READY or reply frame among them puts
the session past READY (`FrameTrack.frame_sealed`, `ReadyPost.Past`), which the phase excludes
(`ReadyUnsent.not_past`). So no planned frame carries a nonce, and the schedule is empty
(`nonceSchedule_nil`).

Consumers: `doc_authorized` (DOC CALL) and `ready_window` (READY CALL). -/

namespace ProvableZdr.Gate.Proof.QuietRest.ParentWire
open Spec Spec.Gate LinuxUser

/-- The session has not sent READY: a phase before READY, the document or a FAIL being sent back
to one, or READY being sent. -/
def ReadyUnsent (m : Monitor) : Prop :=
  match m.session.phase with
  | .attest | .drawing .. | .nsm .. | .load .. | .creating .. | .weights .. | .writing .. => True
  | .sending _ (.attest) | .sending _ (.load _) | .sending _ (.weights ..) => True
  | .sending f (.ready _ _) => f.kind = 0x85
  | _ => False

theorem ReadyUnsent.not_past {m : Monitor} (unsent : ReadyUnsent m) :
    ¬ ReadyPost.Past m.session.phase := by
  unfold ReadyUnsent at unsent
  intro past
  cases hp : m.session.phase with
  | sending f nx =>
    rw [hp] at unsent past
    obtain ⟨k, done⟩ := past
    cases nx with
    | ready keys j => exact k unsent
    | paused => exact unsent
    | _ =>
      rcases done with eq | ⟨_, _, eq⟩ <;> cases eq
  | _ => rw [hp] at unsent past; first | exact unsent | exact past

/-- **At a frame CALL before READY is sent, READY is not reserved and the counter is 0.** -/
theorem ready_unreserved {h s w i u es} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (hist : h ≠ []) (sel : Control.selected s) (run : Engine.step P s (.run i) = .next u es)
    (quiet : NoEmission h s (.run i) u es) (cut : CutArrival h s (.run i) u es w)
    (on : Control.selected u) (target : u.RIP.toNat ∈ ReleasePC.frameWrites)
    (unsent : ReadyUnsent (monAt installed h)) : w.ready = false ∧ w.next = 0 := by
  obtain ⟨tail, zero⟩ := frame_fresh inv src hist sel run quiet cut on target
  obtain ⟨f, next, phase', -, -⟩ := (cut inv.endpoint.memory).send on.1 target
  have phase : (monAt installed h).session.phase = .sending f next := by
    simpa only [quiet.2.2.2.2] using phase'
  have sealed := FrameTrack.frame_sealed inv src sel run on target phase zero
  have none : (planned installed h w).filterMap sealNonce = [] := by
    rw [List.filterMap_eq_nil_iff]
    intro g mem
    have mem' : g ∈ framesAt installed h := by simpa [planned, tail] using mem
    cases hk : sealNonce g with
    | none => rfl
    | some n =>
      exfalso
      have k : FrameTrack.SealedKind g := by
        unfold sealNonce at hk
        unfold FrameTrack.SealedKind
        by_cases a : g.kind = 0x85
        · exact .inl a
        · by_cases b : g.kind = 0x82
          · exact .inr b
          · simp [a, b] at hk
      exact unsent.not_past (sealed g mem' k)
  have budget := inv.ledger.budget
  rw [none] at budget
  exact Cut.nonceSchedule_nil budget

end ProvableZdr.Gate.Proof.QuietRest.ParentWire
