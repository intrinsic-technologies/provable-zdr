import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.ParentRejectPhase
import ProvableZdr.Gate.Proof.Sub.SealSite.ReleaseFold
import ProvableZdr.Gate.Proof.Machine.Cut.CursorUnique

/-! # The record a recoverable FAIL resumes

`FailOrigin h s`: at PID 1's anchor state `(h, s)` on the way to the FAIL header `0x40105c`
there is an earlier record point `(h0, s0, w0)` such that
* its record (`RecordMemory`, of the record point's phase) holds at `s0`;
* no edge since `h0` emitted vsock output;
* the static block (`Pid1Entries.Static`, which holds every byte of a record) is the same at `s`
  as at `s0`;
* a FAIL that the monitor sends at the end of any quiet stretch after `h`, and that does not
  pause, resumes the record point's phase.

`fail_window` (`ParentFailWindow.lean`) carries this from the anchor to the FAIL CALL. The anchors
are the five read-section rejection jumps (`reject_origin`, here) and the REQ/END marker
`0x400e89` (`req_origin`, `ParentFailReqOrigin.lean`).

* `raw_of_silent`, `cursor_of_raw`: no vsock output on a suffix keeps the session stream, hence
  the cursor.
* `record_carry`: a record keeps along an extension of the history when the static block is
  unchanged. -/

namespace ProvableZdr.Gate.Proof.QuietRest.ParentWire
open Spec Spec.Gate LinuxUser LinuxUserPrelude Pid1Entries

/-- The record point a recoverable FAIL sent after `(h, s)` resumes. -/
def FailOrigin (h : List Edge) (s : KernelState) : Prop :=
  ∃ h0 s0 w0 rest, h = h0 ++ rest ∧ Invariant installed h0 s0 w0 ∧
    RecordMemory s0 (rxAt installed h0) (monAt installed h0).session.phase w0.ready w0.next ∧
    (∀ y ∈ rest, y.events.filterMap installed.vsock.output = []) ∧
    (∀ a, Static a → Control.gateByte s a = Control.gateByte s0 a) ∧
    ∀ (B : List Edge) next, (∀ y ∈ B, Sub.SealSite.QuietEdge y) →
      (monAt installed (h ++ B)).session.phase = .sending fail next → next ≠ .paused →
      next = (monAt installed h0).session.phase

/-- No vsock output on `suf` keeps the session stream. -/
theorem raw_of_silent {pre suf : List Edge}
    (silent : ∀ y ∈ suf, y.events.filterMap installed.vsock.output = []) :
    rawAt installed (pre ++ suf) = rawAt installed pre := by
  have out : vsockOut installed.vsock (history (pre ++ suf)) = vsockOut installed.vsock (history pre) := by
    unfold vsockOut history
    rw [List.flatMap_append]
    have none : suf.flatMap (fun e => (e.events.filterMap installed.vsock.output).map (e.actor, ·)) = [] := by
      rw [List.flatMap_eq_nil_iff]
      intro e mem
      rw [silent e mem]
      rfl
    rw [none, List.append_nil]
  unfold rawAt
  rw [out]

/-- The cursor is determined by the session stream. -/
theorem cursor_of_raw {pre suf : List Edge} {s0 s : KernelState} {w0 w : Cursor}
    (inv0 : Invariant installed pre s0 w0) (inv : Invariant installed (pre ++ suf) s w)
    (raw : rawAt installed (pre ++ suf) = rawAt installed pre) : w = w0 :=
  Cut.cursor_of_suffix inv0 inv (congrArg records raw) raw

private theorem little4 (n : Nat) : (littleBytes 4 n).size = 4 := Receive.littleBytes4_size n

private theorem little8 (n : Nat) : (littleBytes 8 n).size = 8 := Crypto.littleBytes_size n

/-- A record keeps along an extension of the history when the static block is unchanged. -/
theorem record_carry {s0 u : KernelState} {h0 tail : List Edge} {p : Phase} {ready : Bool}
    {next : Nat} (rec : RecordMemory s0 (rxAt installed h0) p ready next)
    (static : ∀ a, Static a → Control.gateByte u a = Control.gateByte s0 a) :
    RecordMemory u (rxAt installed (h0 ++ tail)) p ready next := by
  obtain ⟨⟨extra, frames⟩, draws, nsm⟩ := Contracts.Reply.received_prefix installed h0 tail
  have keep {addr : Nat} {bs : ByteArray} (old : bytesAt s0 addr bs) (nonempty : 0 < bs.size)
      (inside : ∀ i < bs.size, Static (addr + i)) : bytesAt u addr bs :=
    Receive.bytesAt_of_gateByte_eq old nonempty fun i hi => static _ (inside i hi)
  have state {v : UInt8} (old : bytesAt s0 0x5510e0 (octets [v])) : bytesAt u 0x5510e0 (octets [v]) :=
    keep old (by show 0 < 1; decide) fun i hi => .inr ⟨by omega, by
      have : i < 1 := hi
      omega⟩
  have keys {k : Keys} (old : keysAt s0 k) : keysAt u k := by
    obtain ⟨req16, rep16, reqAt, repAt⟩ := old
    exact ⟨req16, rep16, keep reqAt (by omega) fun i hi => .inl ⟨by omega, by omega⟩,
      keep repAt (by omega) fun i hi => .inl ⟨by omega, by omega⟩⟩
  have loaded {kw k rest} (old : loadKeys (rxAt installed h0) = some (kw, k, rest)) :
      loadKeys (rxAt installed (h0 ++ tail)) = some (kw, k, rest ++ extra) :=
    Contracts.Reply.loadKeys_extends old frames.symm draws nsm
  cases p <;> simp only [RecordMemory] at rec ⊢
  case attest =>
    exact ⟨state rec.1, rec.2⟩
  case load key =>
    obtain ⟨tag, derived, size, scalar, r⟩ := rec
    exact ⟨state tag, Contracts.Reply.sk_extends draws derived, size,
      keep scalar (by omega) (fun i hi => .inl ⟨by omega, by omega⟩), r⟩
  case weights kw k j =>
    obtain ⟨tag, ⟨rest, load⟩, key, kwAt, size, small, pos, r⟩ := rec
    have posSize := little4 j
    exact ⟨state tag, ⟨_, loaded load⟩, keys key,
      keep kwAt (by omega) (fun i hi => .inl ⟨by omega, by omega⟩), size, small,
      keep pos (by omega) (fun i hi => .inr ⟨by omega, by omega⟩), r⟩
  case ready k i =>
    obtain ⟨tag, ⟨kw, rest, load⟩, key, counter, small, r⟩ := rec
    have counterSize := little8 i
    exact ⟨state tag, ⟨kw, _, loaded load⟩, keys key,
      keep counter (by omega) (fun i hi => .inr ⟨by omega, by omega⟩), small, r⟩

/-- **Path (1).** At a read-section rejection jump taken to the FAIL header, the FAIL resumes the
phase of the walk's record point. -/
theorem reject_origin {h s w i u es} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (run : Engine.step P s (.run i) = .next u es)
    (land : u.RIP = 0x40105c) (pc : s.RIP.toNat ∈ readRejects) : FailOrigin h s := by
  obtain ⟨h0, s0, w0, trail, phase⟩ := Reject.normal_origin inv src sel run land pc
  obtain ⟨rest, split, silent⟩ := trail.since.tail
  refine ⟨h0, s0, w0, rest, split, trail.since.inv0, trail.since.record, silent,
    trail.since.static, ?_⟩
  intro B next quiet sent _
  have kept := Sub.SealSite.quiet_stretch B phase quiet
  rw [sent] at kept
  exact (Phase.sending.inj kept).2

end ProvableZdr.Gate.Proof.QuietRest.ParentWire
