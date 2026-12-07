import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.ParentFailRead
import ProvableZdr.Gate.Contracts.Wire.ReadFrameProtocol

namespace ProvableZdr.Gate.Proof.QuietRest.ParentWire.Reject
open Spec Spec.Gate LinuxUser LinuxUserPrelude CallSetup Pid1Entries Contracts.Wire

/- Source-local adaptation of Pid1Entries.ReadFail that preserves the continuation. -/
/-- The kind test that leads a receiving phase to the FAIL arm. -/
def WrongKind (p : Phase) (t : UInt8) : Prop :=
  match p with
  | .attest => t ≠ 1
  | .load .. => t ≠ 4
  | .weights .. => t ≠ 3
  | .ready .. => t ≠ 2 ∧ t ≠ 6
  | _ => False

/-- Dispatch of a complete, length-checked frame with the wrong kind sends FAIL
and retains the old receiving phase as its continuation. -/
theorem wrong_frame {s : Session} (f : Frame) (recv : Receiving s.phase)
    (fits : f.body.size < 2^32) (ok : lengthOk s.phase f.kind f.body.size = true)
    (wrong : WrongKind s.phase f.kind) :
    (step {s with pending := .empty} (.wire f.encode)).phase = .sending fail s.phase := by
  let clean : Session := {s with pending := .empty}
  have bytes : clean.pending ++ f.encode = f.encode := ByteArray.empty_append
  obtain ⟨magic, tag, n, payload⟩ := encoded_fields f fits
  have size := encoded_size f
  have parsed := read_parse (s := clean) recv f.encode (by rw [bytes, n, size]; omega)
  cases parsed with
  | buffer short same =>
    rw [bytes, n, size] at short
    rcases short with short | short <;> omega
  | reject _ bad _ _ =>
    rw [bytes, header_length, tag, n] at bad
    rcases bad with bad | bad
    · exact (bad magic).elim
    · exact absurd (ok.symm.trans bad) (by decide)
  | dispatch _ _ _ _ run =>
    change (step clean (.wire f.encode)).phase = _
    rw [run, bytes, tag, size, payload, read_dispatch_eq]
    cases s with
    | mk life phase pending actions =>
      cases recv <;> simp only [WrongKind] at wrong <;>
        first
        | exact (by simp [clean, wrong, Contracts.Attempt.sendFrame_def, Contracts.Attempt.emit_def])
        | (obtain ⟨req, ending⟩ := wrong
           simp [clean, req, ending, Contracts.Attempt.sendFrame_def, Contracts.Attempt.emit_def])

/-- The stored state byte selects the same kind check as the monitor's receiving phase. -/
private def wrongByte (b t : UInt8) : Prop :=
  match b with
  | 0 => t ≠ 1
  | 1 => t ≠ 4
  | 2 => t ≠ 3
  | 3 => t ≠ 2 ∧ t ≠ 6
  | _ => False

private theorem record_byte {s : KernelState} {rx : Received} {p : Phase} {ready next}
    (rec : RecordMemory s rx p ready next) {b : UInt8} (byte : Control.gateByte s 0x5510e0 = some b) :
    b.toNat ≤ 3 ∧ ∀ t, wrongByte b t → WrongKind p t := by
  cases p <;> simp only [RecordMemory] at rec
  all_goals
    have same := Option.some.inj (byte.symm.trans (stateByte rec.1))
    subst b
    exact ⟨by decide, fun _ h => h⟩

private theorem at_origin {h0 s0 w0 h s} (trail : Trail h0 s0 w0 h s) {b : UInt8}
    (byte : Control.gateByte s 0x5510e0 = some b) :
    b.toNat ≤ 3 ∧ ∀ t, wrongByte b t → WrongKind (monAt installed h0).session.phase t :=
  record_byte trail.since.record
    ((trail.since.static _ (Or.inr ⟨by decide, by decide⟩)).symm.trans byte)

private theorem jump_taken {h s w i u es} (inv : Invariant installed h s w)
    (active : Control.selected s) (step : Engine.step P s (.run i) = .next u es)
    (land : u.RIP = 0x40105c) (a : BitVec 64) (cc : BitVec 4) (d : BitVec 32)
    (pc : s.RIP.toNat = a.toNat)
    (checked : (JumpForm.jcc32 cc d).check a = true := by decide +kernel)
    (range : 0x400000 ≤ a.toNat ∧ a.toNat < 0x407000 := by decide)
    (away : BitVec.add a (BitVec.ofNat 64 (JumpForm.jcc32 cc d).length) ≠ 0x40105c := by decide) :
    Taken cc (cap s) := by
  have rip : s.RIP = a := BitVec.eq_of_toNat_eq pc
  obtain ⟨_, _, _, dest⟩ := Receive.jumpForm_step_exact (.jcc32 cc d) inv.endpoint.refined.machine
    active (pc ▸ range.1) (pc ▸ range.2) (rip ▸ checked) step
  by_cases nt : Taken cc (cap s)
  · exact nt
  apply False.elim
  change ¬ X86Proofs.condHolds cc (X86Proofs.StatusFlags.ofRFLAGS s.RFLAGS) = true at nt
  change u.RIP = (if X86Proofs.condHolds cc (X86Proofs.StatusFlags.ofRFLAGS s.RFLAGS) then _
    else BitVec.add s.RIP _) at dest
  simp only [nt, rip, land] at dest
  exact away dest.symm

private theorem reading_normal {p} (ready : Receiving p) : p ≠ .paused := by cases ready <;> simp

private theorem send_of_done {h0 s0 w0 h s} (trail : Trail h0 s0 w0 h s)
    (done : DoneRead h0 h s (cap s)) {b : UInt8} (byte : Control.gateByte s 0x5510e0 = some b)
    (reject : ∀ t : UInt8, (cap s).get .r12 = BitVec.ofNat 64 t.toNat → wrongByte b t) :
    (monAt installed h).session.phase = .sending fail (monAt installed h0).session.phase := by
  obtain ⟨t, body, ok, fits, fed, kind, _⟩ := done.input.encoded
  exact (congrArg Session.phase fed.1).trans (wrong_frame ⟨t, body⟩ trail.since.receiving fits ok
    ((at_origin trail byte).2 t (reject t kind)))

/-- A wrong-kind branch sends FAIL and resumes the receiving phase of its record point: the
walk's trail from that record point, and the monitor sending `fail` with the record point's phase
as continuation. -/
theorem normal_origin {h s w i u es} (inv : Invariant installed h s w) (source : SourceFacts h s)
    (active : Control.selected s) (step : Engine.step P s (.run i) = .next u es)
    (land : u.RIP = 0x40105c) (src : s.RIP.toNat ∈ readRejects) :
    ∃ h0 s0 w0, Trail h0 s0 w0 h s ∧
      (monAt installed h).session.phase = .sending fail (monAt installed h0).session.phase := by
  have vis := (read_trace inv source).2.1.visible _ (Control.activeContext active.1 active.2)
  change Vis s.RIP.toNat h s (cap s) at vis
  simp only [readRejects, List.mem_cons, List.not_mem_nil, or_false] at src
  rcases src with pc | pc | pc | pc | pc <;> rw [pc] at vis <;> unfold Vis at vis
  · rw [show locTable.lookup 0x400d1b = some .stateJa from by decide] at vis
    have taken := jump_taken inv active step land 0x400d1b 7 0x33b pc
    obtain ⟨_, _, _, trail, _, b, byte, _, ja⟩ := vis
    exact (Nat.not_lt_of_ge (at_origin trail byte).1 (ja taken)).elim
  · rw [show locTable.lookup 0x400d2c = some .attestJne from by decide] at vis
    have taken := jump_taken inv active step land 0x400d2c 5 0x32a pc
    obtain ⟨_, _, _, trail, done, byte, flags⟩ := vis
    refine ⟨_, _, _, trail, send_of_done trail done byte ?_⟩
    intro t kind
    intro eq
    subst t
    apply flags.mpr _ taken
    rw [kind]
    decide
  · rw [show locTable.lookup 0x400da2 = some .weightsJne from by decide] at vis
    have taken := jump_taken inv active step land 0x400da2 5 0x2b4 pc
    obtain ⟨_, _, _, trail, done, byte, flags⟩ := vis
    refine ⟨_, _, _, trail, send_of_done trail done byte ?_⟩
    intro t kind
    intro eq
    subst t
    apply flags.mpr _ taken
    rw [kind]
    decide
  · rw [show locTable.lookup 0x400e83 = some .reqJne from by decide] at vis
    have taken := jump_taken inv active step land 0x400e83 5 0x1d3 pc
    obtain ⟨_, _, _, trail, done, byte, flags⟩ := vis
    refine ⟨_, _, _, trail, send_of_done trail done byte ?_⟩
    intro t kind
    constructor <;> intro eq <;> subst t <;> apply flags.mpr _ taken <;> rw [kind] <;> decide
  · rw [show locTable.lookup 0x400fb2 = some .loadJne from by decide] at vis
    have taken := jump_taken inv active step land 0x400fb2 5 0xa4 pc
    obtain ⟨_, _, _, trail, done, byte, flags⟩ := vis
    refine ⟨_, _, _, trail, send_of_done trail done byte ?_⟩
    intro t kind
    intro eq
    subst t
    apply flags.mpr _ taken
    rw [kind]
    decide

/-- A wrong-kind branch reuses the receiving phase of that record. -/
theorem normal {h s w i u es} (inv : Invariant installed h s w) (source : SourceFacts h s)
    (active : Control.selected s) (step : Engine.step P s (.run i) = .next u es)
    (land : u.RIP = 0x40105c) (src : s.RIP.toNat ∈ readRejects) :
    ∃ next, (monAt installed h).session.phase = .sending fail next ∧ next ≠ .paused := by
  obtain ⟨_, _, _, trail, phase⟩ := normal_origin inv source active step land src
  exact ⟨_, phase, reading_normal trail.since.receiving⟩

end ProvableZdr.Gate.Proof.QuietRest.ParentWire.Reject
