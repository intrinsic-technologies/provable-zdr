import ProvableZdr.Gate.Proof.Sub.SealSite.PlainOutputEncoding
import ProvableZdr.Gate.Proof.Sub.SealSite.PlainReadTail

namespace ProvableZdr.Gate.Proof.Sub.SealSite.Plain
open Spec Spec.Gate LinuxUser LinuxUserProofs

/-- The record on the output arm. Bytes after the returned prefix can already
contain bytes that remain queued after a short copy. -/
structure OutputPayload (s : KernelState) (out : ByteArray) (pipe : List UInt8) : Prop where
  magic : ∀ j, j < 3 → Control.gateByte s (0x5510f1+j) = some (tagByte j)
  captured : ∀ j, j < recordUsed out → Control.gateByte s (0x5510fa+j) = out.data[j]?
  tail : OutputTail s (0x5510fa + recordUsed out) (0x3618 - recordUsed out) pipe

theorem OutputPayload.start {s pipe} (rec : Rec s unstarted) : OutputPayload s .empty pipe := by
  refine ⟨fun j hj => (rec j (by omega)).trans (unstarted_byte j (by omega)),fun j hj => ?_,?_⟩
  · exact (Nat.not_lt_zero j hj).elim
  · intro k hk
    left
    change k < 0x3618 at hk
    change Control.gateByte s (0x5510fa + k) = some 0
    have b := (rec (9+k) (by omega)).trans (unstarted_byte (9+k) (by omega))
    rw [← Nat.add_assoc] at b
    simpa only [tagByte,show ¬9+k = 0 by omega,show ¬9+k = 1 by omega,show ¬9+k = 2 by omega,
      show ¬9+k = 3 by omega,ite_false] using b

theorem OutputPayload.frame {s u out p q} (payload : OutputPayload s out p) (appended : p <+: q)
    (same : ∀ a, 0x5510f1 ≤ a → a < 0x554712 → Control.gateByte u a = Control.gateByte s a) :
    OutputPayload u out q := by
  have cap : recordUsed out ≤ 0x3618 := Nat.min_le_right ..
  refine ⟨fun j hj => (same _ (by omega) (by omega)).trans (payload.magic j hj),
    fun j hj => (same _ (by omega) (by omega)).trans (payload.captured j hj),?_⟩
  exact payload.tail.append appended (fun j hj => same _ (by omega) (by omega))

/-- When the record has room, the returned bytes extend its prefix, and the
speculatively copied suffix moves with the remaining pipe content. -/
theorem OutputPayload.read {s u out piece p q} (payload : OutputPayload s out p)
    (room : out.size + piece.size ≤ 0x3618)
    (same : ∀ a, 0x5510f1 ≤ a → a < 0x5510fa + out.size → Control.gateByte u a = Control.gateByte s a)
    (pieceAt : ∀ j, j < piece.size → Control.gateByte u (0x5510fa + out.size + j) = piece.data[j]?)
    (tail : OutputTail u (0x5510fa + out.size + piece.size) (0x3618-out.size-piece.size) q) :
    OutputPayload u (out ++ piece) q := by
  have old : recordUsed out = out.size := Nat.min_eq_left (by omega)
  have used : recordUsed (out ++ piece) = out.size + piece.size := by
    unfold recordUsed; rw [ByteArray.size_append,Nat.min_eq_left room]
  refine ⟨fun j hj => (same _ (by omega) (by omega)).trans (payload.magic j hj),?_,?_⟩
  · intro j hj
    rw [used] at hj
    rw [ByteArray.data_append,Array.getElem?_append,show out.data.size = out.size from rfl]
    by_cases inside : j < out.size
    · rw [ite_eq_left inside]
      exact (same _ (by omega) (by omega)).trans (payload.captured j (old ▸ inside))
    · rw [ite_eq_right inside]
      have read := pieceAt (j-out.size) (by omega)
      rwa [show 0x5510fa+out.size+(j-out.size) = 0x5510fa+j by omega] at read
  · rw [used,← Nat.add_assoc,← Nat.sub_sub]; exact tail

/-- Once full, all later reads target the stack scratch. -/
theorem OutputPayload.discard {s u out piece p q} (payload : OutputPayload s out p) (full : 0x3618 ≤ out.size)
    (same : ∀ a, 0x5510f1 ≤ a → a < 0x554712 → Control.gateByte u a = Control.gateByte s a) :
    OutputPayload u (out ++ piece) q := by
  have old : recordUsed out = 0x3618 := Nat.min_eq_right full
  have used : recordUsed (out ++ piece) = 0x3618 := by
    unfold recordUsed; rw [ByteArray.size_append,Nat.min_eq_right (by omega)]
  refine ⟨fun j hj => (same _ (by omega) (by omega)).trans (payload.magic j hj),?_,?_⟩
  · intro j small
    rw [used] at small
    rw [ByteArray.data_append,Array.getElem?_append,show out.data.size = out.size from rfl,
      ite_eq_left (show j < out.size by omega)]
    exact (same _ (by omega) (by omega)).trans (payload.captured j (old ▸ small))
  · rw [used]; intro j hj; omega

/-- At EOF there is no speculative suffix left. Every record byte outside
the fields written by the header agrees with the sealed frame. -/
theorem OutputPayload.eof {s out} (payload : OutputPayload s out []) (st : BitVec 32) :
    ∀ k, k < 0x3621 → k < 3 ∨ 9 ≤ k → Control.gateByte s (0x5510f1 + k) =
      (frameOf (observedEnding ⟨st⟩ none) out).data[k]? := by
  obtain ⟨magic,data⟩ := outputFrameBytes st out
  intro k small region
  rcases region with tag | body
  · exact (payload.magic _ tag).trans (magic _ tag).symm
  · let j := k - 9
    have off : k = 9 + j := by dsimp [j]; omega
    have bound : j < 0x3618 := by omega
    rw [off,data j bound]
    by_cases inside : j < recordUsed out
    · rw [ite_eq_left inside,← Nat.add_assoc]
      exact payload.captured _ inside
    · rw [ite_eq_right inside]
      have clear := payload.tail.eof (j-recordUsed out) (by omega)
      rwa [show 0x5510fa+recordUsed out+(j-recordUsed out) = 0x5510f1+(9+j) by omega] at clear

end ProvableZdr.Gate.Proof.Sub.SealSite.Plain
