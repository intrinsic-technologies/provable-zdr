import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.ParentFailOrigin
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.Src.LoadEntry
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.WalkRunCore
import ProvableZdr.Gate.Proof.Sub.SealSite.ReleaseFold
import ProvableZdr.Gate.Contracts.Wire.ReadFrameProtocol

/-! # FAIL from the REQ/END arm: the origin at the marker `0x400e89`

The FAIL path entered from the REQ arm's return `0x400ea5` has its last anchor at the REQ/END
marker `0x400e89`. There the read-section walk (`walk_src`, clause `ReqAt`) gives the record
point the frame was read from: a READY phase `.ready k j` (state byte 3), the static bytes and the
silence of the vsock since it, and the session that dispatching exactly that REQ (kind 2) or END
(kind 6) frame leaves. That dispatch (`req_frame`) starts the attempt, truncates, or sends FAIL
with continuation `.ready k j`. A stretch of quiet edges moves none of these phases
(`starting_nsm`, `truncating_nsm`, `stretch_keep`, `Sub.SealSite.quiet_stretch`), so a FAIL send
after the marker resumes the phase of the record point (`req_origin'`). -/

namespace ProvableZdr.Gate.Proof.QuietRest.ParentWire
open Spec Spec.Gate LinuxUser LinuxUserPrelude CallSetup Pid1Entries Contracts.Wire Sub.SealSite
open ProvableZdr.Gate.Contracts.Attempt (advance_def drain_def reading_def)

/-- An NSM reply does not move a starting session. -/
private theorem starting_nsm {S : Session} {k i} (ph : S.phase = .starting k i) (raw : ByteArray) :
    step S (.nsm raw) = S := by
  obtain ⟨life, p, bytes, acts⟩ := S
  cases ph
  unfold step
  rw [advance_def]
  simp only []
  rw [drain_def]
  simp only [reading_def, Bool.not_false, Bool.true_or, ↓reduceIte, pure, Id.run]

/-- An NSM reply does not move a truncating session. -/
private theorem truncating_nsm {S : Session} (ph : S.phase = .truncating) (raw : ByteArray) :
    step S (.nsm raw) = S := by
  obtain ⟨life, p, bytes, acts⟩ := S
  cases ph
  unfold step
  rw [advance_def]
  simp only []
  rw [drain_def]
  simp only [reading_def, Bool.not_false, Bool.true_or, ↓reduceIte, pure, Id.run]

/-- A stretch of quiet edges keeps any phase that NSM replies do not move. -/
private theorem stretch_keep {p : Phase}
    (nsm : ∀ {S : Session}, S.phase = p → ∀ raw, step S (.nsm raw) = S) :
    ∀ (B : List Edge) {h : List Edge}, (monAt installed h).session.phase = p →
      (∀ y ∈ B, QuietEdge y) → (monAt installed (h ++ B)).session.phase = p
  | [], h, s0, _ => by simpa using s0
  | y :: B, h, s0, quiet => by
    have eq : h ++ y :: B = (h ++ [y]) ++ B := by simp
    rw [eq]
    apply stretch_keep nsm B _ (fun z mem => quiet z (List.mem_cons_of_mem _ mem))
    rw [quiet_session (nsm s0) (quiet y List.mem_cons_self)]
    exact s0

/-- Dispatch of a complete REQ or END frame in a READY phase starts the attempt, truncates, or
sends FAIL and keeps the READY phase as its continuation. -/
theorem req_frame {s : Session} {k i} (f : Frame) (ready : s.phase = .ready k i)
    (fits : f.body.size < 2^32) (kind : f.kind = 2 ∨ f.kind = 6) :
    (step {s with pending := .empty} (.wire f.encode)).phase = .sending fail (.ready k i) ∨
    (step {s with pending := .empty} (.wire f.encode)).phase = .starting k i ∨
    (step {s with pending := .empty} (.wire f.encode)).phase = .truncating := by
  let clean : Session := {s with pending := .empty}
  have recv : Receiving clean.phase := by change Receiving s.phase; rw [ready]; constructor
  have bytes : clean.pending ++ f.encode = f.encode := ByteArray.empty_append
  obtain ⟨magic, tag, n, payload⟩ := encoded_fields f fits
  have size := encoded_size f
  have parsed := read_parse (s := clean) recv f.encode (by rw [bytes, n, size]; omega)
  cases parsed with
  | buffer short same =>
    rw [bytes, n, size] at short
    rcases short with short | short <;> omega
  | reject _ _ phase _ => exact .inr (.inr phase)
  | dispatch _ _ _ _ run =>
    change (step clean (.wire f.encode)).phase = _ ∨ (step clean (.wire f.encode)).phase = _ ∨
      (step clean (.wire f.encode)).phase = _
    rw [run, bytes, tag, size, payload, read_dispatch_eq]
    cases s with
    | mk life phase pending actions =>
      change phase = _ at ready
      subst ready
      rcases kind with kd | kd <;> simp only [clean, kd]
      · split <;> simp [Contracts.Attempt.sendFrame_def, Contracts.Attempt.emit_def]
      · split <;> simp [Contracts.Attempt.sendFrame_def, Contracts.Attempt.emit_def,
          Contracts.Attempt.pause_def]

/-- At the REQ/END marker: the walk's record point `(h0, s0, w0)`, its record, no output and the
static bytes since it, and every FAIL sent after a quiet stretch from the marker resumes the
record point's phase. This is `FailOrigin h s` unfolded. -/
theorem req_origin' {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (pc : s.RIP.toNat = 0x400e89) :
    ∃ h0 s0 w0 rest, h = h0 ++ rest ∧ Invariant installed h0 s0 w0 ∧
      RecordMemory s0 (rxAt installed h0) (monAt installed h0).session.phase w0.ready w0.next ∧
      (∀ y ∈ rest, y.events.filterMap installed.vsock.output = []) ∧
      (∀ a, Static a → Control.gateByte s a = Control.gateByte s0 a) ∧
      ∀ (B : List Edge) next, (∀ y ∈ B, QuietEdge y) →
        (monAt installed (h ++ B)).session.phase = .sending fail next → next ≠ .paused →
        next = (monAt installed h0).session.phase := by
  have vis := (walk_src inv src).visible _ (Control.activeContext sel.1 sel.2)
  change Vis s.RIP.toNat h s (cap s) at vis
  rw [pc] at vis
  unfold Vis at vis
  rw [show locTable.lookup 0x400e89 = some .request from by decide] at vis
  obtain ⟨t, kind, -, h0, s0, w0, body, since, ok, fed, -, -, state⟩ := vis.1
  obtain ⟨rest, split, silent⟩ := since.tail
  refine ⟨h0, s0, w0, rest, split, since.inv0, since.record, silent, since.static, ?_⟩
  have stored := since.record
  have byte0 : Control.gateByte s0 0x5510e0 = some 3 :=
    (since.static _ (Or.inr ⟨by decide, by decide⟩)).symm.trans state
  obtain ⟨k, j, ready⟩ : ∃ k j, (monAt installed h0).session.phase = .ready k j := by
    generalize (monAt installed h0).session.phase = ph at stored
    cases ph <;> simp only [RecordMemory] at stored
    all_goals first
      | exact ⟨_, _, rfl⟩
      | exact absurd ((stateByte stored.1).symm.trans byte0) (by decide)
      | exact absurd ((stateByte stored).symm.trans byte0) (by decide)
      | exact stored.elim
  have fits : body.size < 2^32 := by
    rcases kind with rfl | rfl <;> simp only [lengthOk, beq_iff_eq] at ok <;> omega
  have disp := req_frame ⟨t, body⟩ ready fits kind
  rw [← fed.1] at disp
  intro B next quiet phase _
  rcases disp with d | d | d
  · rw [quiet_stretch B d quiet] at phase
    rw [ready]
    exact (Phase.sending.inj phase).2.symm
  · rw [stretch_keep starting_nsm B d quiet] at phase
    cases phase
  · rw [stretch_keep truncating_nsm B d quiet] at phase
    cases phase

/-- **The REQ/END origin** (path 2 of `fail_window`): `FailOrigin` at the marker `0x400e89`. -/
theorem req_origin {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (pc : s.RIP.toNat = 0x400e89) : FailOrigin h s :=
  req_origin' inv src sel pc

end ProvableZdr.Gate.Proof.QuietRest.ParentWire
