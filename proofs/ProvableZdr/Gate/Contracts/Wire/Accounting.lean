import ProvableZdr.Gate.Contracts.Wire.Parser
import ProvableZdr.Gate.Proof.Invariant

namespace ProvableZdr.Gate.Contracts.Wire
open Spec Spec.Gate Proof

private theorem list_loop (b : ByteArray) (i : Nat) (acc : List UInt8) :
    ByteArray.toList.loop b i acc = acc.reverse ++ b.data.toList.drop i := by
  rw [ByteArray.toList.loop]
  split
  next h =>
    rw [list_loop b (i+1), List.drop_eq_getElem_cons (l := b.data.toList) (i := i) (by simpa using h)]
    simp [ByteArray.get!, h, List.append_assoc]
  next h => simp [List.drop_eq_nil_of_le (by simpa using Nat.le_of_not_gt h : b.data.toList.length ≤ i)]
termination_by b.size - i

theorem bytes_list (b : ByteArray) : b.toList = b.data.toList :=
  (list_loop b 0 []).trans (by simp)

theorem stream_list (fs : List Frame) :
    (stream fs).toList = fs.flatMap (fun f => f.encode.toList) := by
  induction fs with
  | nil => rw [bytes_list]; rfl
  | cons f fs ih =>
    simp only [stream, List.flatMap_cons]
    rw [bytes_list, ByteArray.toList_data_append, ← bytes_list, ← bytes_list, ih]

private theorem stream_size (fs : List Frame) : (stream fs).size = encodedLength fs := by
  unfold encodedLength
  rw [← stream_list, bytes_list]
  simp

/-- A cursor without a reserved tail pins the entire stream by equality. -/
theorem complete_stream {m h s w} (ep : Endpoint m h s w) (clear : w.tail = none) :
    rawAt m h = stream (framesAt m h) := by
  have bound := ep.bytes
  have len := ep.tail
  simp only [planned, clear, Option.toList_none, List.append_nil] at bound
  simp only [TailSource, clear] at len
  rw [← stream_list, bytes_list, bytes_list] at bound
  apply ByteArray.ext
  apply Array.toList_inj.mp
  exact bound.eq_of_length (by simpa [stream_size] using len)

theorem stream_of_boundary {m h s w} (ep : Endpoint m h s w)
    (boundary : (rawAt m h).size = encodedLength (framesAt m h)) :
    rawAt m h = stream (framesAt m h) := by
  apply complete_stream ep
  cases htail : w.tail with
  | none => rfl
  | some f =>
    have impossible := ep.tail
    rw [htail] at impossible
    change encodedLength (framesAt m h) < (rawAt m h).size ∧ _ at impossible
    exact False.elim ((Nat.ne_of_lt impossible.1) boundary.symm)

/-- A write can block after emitting the first bytes. Reserve the actual
monitor frame immediately and retain the edge identifying its source. -/
theorem reserve_partial {m h s w e f next ready i n}
    (ep : Endpoint m h s w) (clear : w.tail = none)
    (sending : (monAt m h).session.phase = .sending f next)
    (bounded : ∀ g ∈ framesAt m h, g.body.size < 2^32)
    (fits : f.body.size < 2^32) (positive : 0 < n) (short : n < f.encode.size)
    (output : rawAt m (h ++ [e]) = rawAt m h ++ f.encode.extract 0 n)
    (auth : Reserve (rxAt m (h ++ [e])) w.ready w.next f ready i) :
    let v : Cursor := ⟨some f, ready, i⟩
    TailSource m (h ++ [e]) v.tail ∧
    WireDelta (rxAt m (h ++ [e])) (planned m h w) w (planned m (h ++ [e]) v) v := by
  intro v
  have prev := complete_stream ep clear
  have parsed : framesAt m (h ++ [e]) = framesAt m h := by
    change records (rawAt m (h ++ [e])) = _
    rw [output, prev, records_stream_partial _ _ bounded fits short]
  have oldSize : (rawAt m h).size = encodedLength (framesAt m h) :=
    (congrArg ByteArray.size prev).trans (stream_size _)
  have grew : encodedLength (framesAt m h) < (rawAt m (h ++ [e])).size := by
    rw [output, ByteArray.size_append, oldSize, ByteArray.size_extract]
    omega
  refine ⟨?_, ?_⟩
  · change TailSource m (h ++ [e]) (some f)
    unfold TailSource
    rw [parsed]
    exact ⟨grew, h, e, [], next, rfl, Nat.le_of_eq oldSize, grew, sending⟩
  · simpa [planned, v, parsed, clear] using (WireDelta.send (old := framesAt m h) (v := v) auth)

/-- If the tail was already reserved, completing it leaves the plan and nonce
budget intact. This applies even after arbitrarily many credit stalls. -/
theorem finish_reserved {m h w e f}
    (reserved : w.tail = some f)
    (bounded : ∀ g ∈ framesAt m h ++ [f], g.body.size < 2^32)
    (output : rawAt m (h ++ [e]) = stream (framesAt m h ++ [f])) :
    let v := {w with tail := none}
    TailSource m (h ++ [e]) v.tail ∧
    WireDelta (rxAt m (h ++ [e])) (planned m h w) w (planned m (h ++ [e]) v) v := by
  intro v
  have parsed : framesAt m (h ++ [e]) = framesAt m h ++ [f] := by
    change records (rawAt m (h ++ [e])) = _
    rw [output, records_stream _ bounded]
  refine ⟨?_, ?_⟩
  · change (rawAt m (h ++ [e])).size = _
    rw [output, parsed, stream_size]
  · simpa [v, planned, parsed, reserved] using
      (WireDelta.keep (rx := rxAt m (h ++ [e])) (old := framesAt m h ++ [f]) (w := w) (v := v) rfl rfl)

/-- A write that emits the whole frame on its first decision reserves exactly
once and leaves no partial frame. -/
theorem reserve_complete {m h w e f ready i} (clear : w.tail = none)
    (bounded : ∀ g ∈ framesAt m h ++ [f], g.body.size < 2^32)
    (output : rawAt m (h ++ [e]) = stream (framesAt m h ++ [f]))
    (auth : Reserve (rxAt m (h ++ [e])) w.ready w.next f ready i) :
    let v : Cursor := ⟨none, ready, i⟩
    TailSource m (h ++ [e]) v.tail ∧
    WireDelta (rxAt m (h ++ [e])) (planned m h w) w (planned m (h ++ [e]) v) v := by
  intro v
  have parsed : framesAt m (h ++ [e]) = framesAt m h ++ [f] := by
    change records (rawAt m (h ++ [e])) = _
    rw [output, records_stream _ bounded]
  refine ⟨?_, ?_⟩
  · change (rawAt m (h ++ [e])).size = _
    rw [output, parsed, stream_size]
  · simpa [v, planned, parsed, clear] using (WireDelta.send (old := framesAt m h) (v := v) auth)

/-- A further credit grant may emit another prefix and block again. The tail
still names the edge which first sent byte zero of this frame. -/
theorem extend_partial {m h w e f n}
    (tail : TailSource m h (some f)) (reserved : w.tail = some f)
    (bounded : ∀ g ∈ framesAt m h, g.body.size < 2^32) (fits : f.body.size < 2^32)
    (short : n < f.encode.size) (nonempty : 0 < n)
    (output : rawAt m (h ++ [e]) = stream (framesAt m h) ++ f.encode.extract 0 n) :
    TailSource m (h ++ [e]) w.tail ∧
    WireDelta (rxAt m (h ++ [e])) (planned m h w) w (planned m (h ++ [e]) w) w := by
  have parsed : framesAt m (h ++ [e]) = framesAt m h := by
    change records (rawAt m (h ++ [e])) = _
    rw [output, records_stream_partial _ _ bounded fits short]
  refine ⟨?_, by rw [planned, planned, parsed]; exact .keep rfl rfl⟩
  rw [reserved]
  unfold TailSource at tail ⊢
  rw [parsed]
  obtain ⟨_, pre, first, post, next, split, lo, hi, ph⟩ := tail
  refine ⟨?_, pre, first, post ++ [e], next, by simp [split], lo, hi, ph⟩
  rw [output, ByteArray.size_append, stream_size, ByteArray.size_extract]
  omega

theorem stream_snoc (fs : List Frame) (f : Frame) : stream (fs ++ [f]) = stream fs ++ f.encode := by
  induction fs with
  | nil => simp [stream]
  | cons _ _ ih => simp [stream, ih, ByteArray.append_assoc]

/-- Emissions from the kernel's iterator concatenate at the old completion
count, including a zero-byte update or completion of the whole payload. -/
theorem append_packet (base bytes : ByteArray) {first last : Nat} (ordered : first ≤ last) :
    (base ++ bytes.extract 0 first) ++ bytes.extract first last =
      base ++ bytes.extract 0 last := by
  rw [ByteArray.append_assoc, ← ByteArray.extract_eq_extract_append_extract first (Nat.zero_le _) ordered]

end ProvableZdr.Gate.Contracts.Wire
