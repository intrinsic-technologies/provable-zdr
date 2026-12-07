import ProvableZdr.Spec.Gate.Trace
import ProvableZdr.Gate.Frames

namespace ProvableZdr.Gate.Contracts.Wire
open Spec Spec.Gate

/-- At the very end of a stream the parser may have a positive fuel balance. -/
private theorem go_end (b : ByteArray) (fuel : Nat) :
    records.go b fuel b.size = [] := by
  cases fuel <;> simp [records.go]

/-- One strict prefix of an encoding yields no record, including a complete
header with an incomplete payload. -/
theorem go_partial (f : Frame) (bounded : f.body.size < 2^32)
    {n : Nat} (short : n < f.encode.size) (fuel : Nat) :
    records.go (f.encode.extract 0 n) fuel 0 = [] := by
  have sz : (f.encode.extract 0 n).size = n := by
    simp [ByteArray.size_extract, Nat.min_eq_left (Nat.le_of_lt short)]
  obtain ⟨magic, _, len, _⟩ := encoded_fields f bounded
  have total := encoded_size f
  cases fuel with
  | zero => rfl
  | succ fuel =>
    by_cases header : n < 8
    · simp [records.go, sz, header]
    · have h3 : min 3 n = 3 := by omega
      have h8 : min 8 n = 8 := by omega
      have truncated : n < 8 + f.body.size := by omega
      simp [records.go, sz, header, ByteArray.extract_extract, h3, h8, magic, len, truncated]

/-- Parsing after an arbitrary byte prefix only inspects the remaining bytes. -/
private theorem go_offset (a b : ByteArray) (fuel pos : Nat) :
    records.go (a ++ b) fuel (a.size + pos) = records.go b fuel pos := by
  induction fuel generalizing pos with
  | zero => rfl
  | succ fuel ih =>
    have byte : (a ++ b)[a.size + (pos+3)]! = b[pos+3]! := by
      by_cases hi : pos + 3 < b.size
      · have hi' : a.size + (pos+3) < (a ++ b).size := by simp; omega
        rw [getElem!_pos (a ++ b) _ hi', getElem!_pos b _ hi, ByteArray.getElem_append_right (by omega)]
        simp
      · rw [getElem!_neg b _ hi, getElem!_neg (a ++ b) _ (by simp; omega)]
    simp only [records.go, ByteArray.size_append, Nat.add_assoc,
      ByteArray.extract_append_size_add, Nat.add_lt_add_iff_left, byte]
    simp only [ih]

private theorem go_head (f : Frame) (b : ByteArray) (bounded : f.body.size < 2^32)
    (fuel : Nat) : records.go (f.encode ++ b) (fuel + 1) 0 = f :: records.go b fuel 0 := by
  obtain ⟨magic, kind, len, body⟩ := encoded_fields f bounded
  have sz := encoded_size f
  have sel (i j : Nat) (hj : j ≤ f.encode.size) :
      (f.encode ++ b).extract i j = f.encode.extract i j := by
    rw [ByteArray.extract_append, Nat.sub_eq_zero_of_le hj, show b.extract (i - f.encode.size) 0 = .empty from ByteArray.extract_eq_empty_iff.mpr (by simp), ByteArray.append_empty]
  have fit : ¬ 8 > f.encode.size + b.size := by omega
  have full : ¬ 8 + f.body.size > f.encode.size + b.size := by omega
  have byte : (f.encode ++ b)[3]! = f.kind := by
    have h : 3 < f.encode.size := by omega
    rw [getElem!_pos (f.encode ++ b) (3 : Nat) (by rw [ByteArray.size_append]; omega), ByteArray.getElem_append_left h,
      ← getElem!_pos f.encode _ h, kind]
  have shift := go_offset f.encode b fuel 0
  simp only [Nat.add_zero, sz] at shift
  simp [records.go, fit, sel 0 3 (by omega), sel 4 8 (by omega), magic, len, full,
    byte, sel 8 (8+f.body.size) (by omega), body, shift]

def stream : List Frame → ByteArray
  | [] => .empty
  | f :: fs => f.encode ++ stream fs

private theorem stream_min (fs : List Frame) : 8 * fs.length ≤ (stream fs).size := by
  induction fs with
  | nil => decide
  | cons f fs ih =>
    simp only [stream, ByteArray.size_append, encoded_size, List.length_cons]
    omega

private theorem go_stream (fs : List Frame) (suffix : ByteArray) (fuel : Nat)
    (bounded : ∀ f ∈ fs, f.body.size < 2^32) (room : fs.length ≤ fuel)
    (tail : ∀ k, records.go suffix k 0 = []) :
    records.go (stream fs ++ suffix) fuel 0 = fs := by
  induction fs generalizing fuel with
  | nil => simpa [stream] using tail fuel
  | cons f fs ih =>
    cases fuel with
    | zero => simp at room
    | succ fuel =>
      simp only [stream, ByteArray.append_assoc]
      rw [go_head _ _ (bounded f List.mem_cons_self)]
      rw [ih fuel (fun g hg => bounded g (List.mem_cons_of_mem _ hg)) (by simpa using room)]

private theorem records_stream_suffix (fs : List Frame) (suffix : ByteArray)
    (bounded : ∀ f ∈ fs, f.body.size < 2^32)
    (tail : ∀ k, records.go suffix k 0 = []) :
    records (stream fs ++ suffix) = fs := by
  have lower := stream_min fs
  apply go_stream fs suffix _ bounded _ tail
  rw [ByteArray.size_append]
  omega

theorem records_stream (fs : List Frame) (bounded : ∀ f ∈ fs, f.body.size < 2^32) :
    records (stream fs) = fs := by
  simpa using records_stream_suffix fs .empty bounded (go_end .empty)

/-- A blocked or short write can end anywhere in the next header or payload.
All earlier records are still recovered exactly. -/
theorem records_stream_partial (fs : List Frame) (f : Frame) {n : Nat}
    (bounded : ∀ g ∈ fs, g.body.size < 2^32) (fits : f.body.size < 2^32)
    (short : n < f.encode.size) :
    records (stream fs ++ f.encode.extract 0 n) = fs :=
  records_stream_suffix fs _ bounded (go_partial f fits short)

end ProvableZdr.Gate.Contracts.Wire
