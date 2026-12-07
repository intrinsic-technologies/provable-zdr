import ProvableZdr.Gate.Contracts.Reply.MonitorFinish
import ProvableZdr.Gate.Contracts.Launch.DeadlinesMonitor
import ProvableZdr.Gate.Proof.Sub.ReadParts.ProtocolAttempts
import ProvableZdr.Gate.Proof.Sub.ChildSetup.ReqAtFormat.Launch.Actions
import ProvableZdr.Gate.Proof.Sub.ChildSetup.ReqAtFormat.Launch.Quiet

/-! # No attempt is active after a REQ or END record, unless one is starting

A REQ or END record read whole in `.ready keys index` leaves the session `.starting` (an accepted
REQ), `.sending fail _` (a rejected record) or `.truncating` (a valid END).

* While the session sends a FAIL frame no attempt is active: `Launch.MonInv.preNone`.
* After a valid END the session's actions are the ready phase's followed by `closeRequestFds`.
  An attempt active at the later cut was created at an edge after the ready cut, since none is
  active there (`ReadParts.active_none_of_receiving`), and at that edge the session was
  `.starting` (`observe_shape`). A session that was `.starting` after a ready phase has a first
  new action that is not `closeRequestFds` (`track_started`). So no attempt is active.

All of it is monitor-level, with no machine state. -/

namespace ProvableZdr.Gate.Proof.Sub.ChildSetup.ReqAtFormat
open Spec Spec.Gate LinuxUser Contracts.Reply

/-- The session at a later cut is the session at an earlier cut after some inputs. -/
theorem session_fold (H : List Edge) {k : Nat} : ∀ k', k ≤ k' → k' ≤ H.length →
    ∃ ins : List Input, (monK H k').session = ins.foldl step (monK H k).session := by
  intro k'
  induction k' with
  | zero =>
    intro le _
    obtain rfl : k = 0 := by omega
    exact ⟨[], rfl⟩
  | succ n ih =>
    intro le bound
    by_cases eq : k = n + 1
    · subst eq; exact ⟨[], rfl⟩
    · obtain ⟨ins, prev⟩ := ih (by omega) (by omega)
      have he : H[n]? = some H[n] := List.getElem?_eq_getElem (by omega)
      obtain ⟨-, -, sess, -⟩ := monK_snoc he
      obtain ⟨more, fold, -⟩ := observe_shape (monK H n) H[n]
      exact ⟨ins ++ more, by rw [sess, fold, prev, List.foldl_append]⟩

/-- An attempt active after a ready cut was started after it: the session's first action after
the ready phase's is not the `closeRequestFds` of a stop. -/
theorem active_started {h0 rest : List Edge} {keys index j}
    (phase : (monAt installed h0).session.phase = .ready keys index)
    (active : (monAt installed (h0 ++ rest)).active = some j) :
    ∃ a more, (monAt installed (h0 ++ rest)).session.actions.toList =
      (monAt installed h0).session.actions.toList ++ a :: more ∧ a ≠ .closeRequestFds := by
  have cut0 : monK (h0 ++ rest) h0.length = cutMon h0 := by
    show cutMon ((h0 ++ rest).take h0.length) = cutMon h0
    rw [List.take_left]
  have cutH : monK (h0 ++ rest) (h0 ++ rest).length = cutMon (h0 ++ rest) := monK_all _
  have none0 : (cutMon h0).active = none :=
    ReadParts.active_none_of_receiving (h := h0) (by rw [phase]; exact .ready keys index)
  obtain ⟨q, recd, -⟩ :=
    (Contracts.Attempt.monitor_inv installed (history (h0 ++ rest))).active j active
  obtain ⟨pLt, lo, hi⟩ := created (h := h0 ++ rest) recd
  have n0 : h0.length ≤ (h0 ++ rest).length := by simp
  -- the attempt is not among the ready cut's
  have below : (cutMon h0).attempts.size ≤ j := by
    have sm := steps_mono (h0 ++ rest) n0
    rw [cut0, cutH] at sm
    obtain ⟨-, -, act⟩ := sm
    rcases act j active with was | big
    · rw [none0] at was; cases was
    · exact big
  have after : h0.length ≤ q.beginAt := by
    apply Classical.byContradiction
    intro lt
    obtain ⟨early, -, -⟩ := steps_mono (h0 ++ rest) (show q.beginAt + 1 ≤ h0.length by omega)
    rw [cut0] at early
    omega
  -- the edge that created it
  have he : (h0 ++ rest)[q.beginAt]? = some (h0 ++ rest)[q.beginAt] :=
    List.getElem?_eq_getElem pLt
  obtain ⟨att, -, sess, -⟩ := monK_snoc he
  obtain ⟨ins, fold, -, -, startAt, -⟩ :=
    observe_shape (monK (h0 ++ rest) q.beginAt) (h0 ++ rest)[q.beginAt]
  obtain ⟨k, keys', started⟩ := startAt j lo (by rw [← att]; exact hi)
  obtain ⟨insA, foldA⟩ := session_fold (h0 ++ rest) q.beginAt after (by omega)
  obtain ⟨insB, foldB⟩ := session_fold (h0 ++ rest) (h0 ++ rest).length
    (show q.beginAt + 1 ≤ (h0 ++ rest).length by omega) (Nat.le_refl _)
  rw [cut0] at foldA
  rw [cutH, sess, fold] at foldB
  -- the session from the ready phase
  have track : Track (cutMon h0).session.actions keys index (cutMon h0).session :=
    .inl ⟨phase, rfl⟩
  have trackX := track_fold (insA ++ ins.take k) track
  rw [List.foldl_append, ← foldA] at trackX
  obtain ⟨a, more, eq, ne⟩ := track_started trackX started (ins.drop k ++ insB)
  have join : (ins.drop k).foldl step
      ((ins.take k).foldl step (monK (h0 ++ rest) q.beginAt).session) =
      ins.foldl step (monK (h0 ++ rest) q.beginAt).session := by
    rw [← List.foldl_append, List.take_append_drop]
  rw [List.foldl_append, join, ← foldB] at eq
  exact ⟨a, more, eq, ne⟩

/-- After a REQ or END record read whole in the ready phase, no attempt is active unless the
session is starting one. -/
theorem idle_of_record {h0 rest : List Edge} {keys index} {t : UInt8} {body : ByteArray}
    (valid : (monAt installed (h0 ++ rest)).valid = true)
    (phase : (monAt installed h0).session.phase = .ready keys index)
    (tags : t = 2 ∨ t = 6)
    (len : lengthOk (.ready keys index) t body.size = true)
    (session : (monAt installed (h0 ++ rest)).session =
      step {(monAt installed h0).session with pending := .empty}
        (.wire (Frame.mk t body).encode)) :
    Idle (monAt installed (h0 ++ rest)) := by
  have pre := (Launch.monAt_monInv installed (h0 ++ rest) valid).preNone
  have failing : fail.kind ≠ 0x82 := by decide
  rcases tags with rfl | rfl
  · have sz : body.size = 1048 := by simpa [lengthOk] using len
    rw [Receive.request_wire_result (s := {(monAt installed h0).session with pending := .empty})
      phase (by simp) sz] at session
    cases opened : openReq keys index ⟨2, body⟩ with
    | some plain =>
      rw [opened] at session
      exact .inr ⟨keys, index, by rw [session]⟩
    | none =>
      rw [opened] at session
      exact .inl (pre (by rw [session]; exact failing))
  · have sz : body.size = 27 := by simpa [lengthOk] using len
    rw [Receive.end_wire_result (s := {(monAt installed h0).session with pending := .empty})
      phase (by simp) sz] at session
    by_cases ok : validEnd keys index ⟨6, body⟩ = true
    · simp only [ok, ↓reduceIte] at session
      cases act : (monAt installed (h0 ++ rest)).active with
      | none => exact .inl act
      | some j =>
        obtain ⟨a, more, eq, ne⟩ := active_started phase act
        rw [session] at eq
        have tail : [Action.closeRequestFds, .truncateModel] = a :: more :=
          List.append_cancel_left (by simpa only [Array.toList_append] using eq)
        cases tail
        exact (ne rfl).elim
    · simp only [ok] at session
      exact .inl (pre (by rw [session]; exact failing))

end ProvableZdr.Gate.Proof.Sub.ChildSetup.ReqAtFormat
