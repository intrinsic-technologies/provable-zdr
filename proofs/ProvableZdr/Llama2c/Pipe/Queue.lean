import ProvableZdr.Llama2c.Pipe.Write

namespace ProvableZdr.Llama2c.Pipe

open LinuxUser

/-- The model acknowledges only the complete shares copied by the reader. -/
theorem consumed_le (q : Pipe) (count copied : Nat) :
    q.consumedLength count copied ≤ count ∧ q.consumedLength count copied ≤ copied := by
  unfold Pipe.consumedLength
  induction q.buffers generalizing count copied with
  | nil => simp [Pipe.consumedLength.go]
  | cons b rest ih =>
    simp only [Pipe.consumedLength.go]
    split
    · omega
    · have := ih (count - min b.bytes.length count) (copied - min b.bytes.length count)
      omega

/-- Removing complete buffers and then part of a buffer drops exactly the returned byte prefix. -/
theorem consume_bytes (q : Pipe) (count : Nat) :
    (q.consume count).buffers.flatMap (·.bytes) = (q.buffers.flatMap (·.bytes)).drop count := by
  change (Pipe.consume.go q.buffers count).flatMap _ = _
  induction q.buffers generalizing count with
  | nil => simp [Pipe.consume.go]
  | cons b rest ih =>
    simp only [Pipe.consume.go, List.flatMap_cons]
    split
    next le => simp [ih, List.drop_append, List.drop_eq_nil_of_le le]
    next gt =>
      simp only [List.flatMap_cons, List.drop_append]
      simp [Nat.sub_eq_zero_of_le (by omega : count ≤ b.bytes.length)]

/-- A first-pass whole-chunk publication appends the bytes in order on either allocation path. -/
theorem putBytes_bytes (q : Pipe) (bs : List UInt8) :
    (putBytes q bs).buffers.flatMap (·.bytes) = q.buffers.flatMap (·.bytes) ++ bs := by
  unfold putBytes
  split
  · simp [Pipe.push]
  next merges =>
    cases tail : q.buffers.getLast? with
    | none => simp [Pipe.mergeLength, tail] at merges
    | some b =>
      have ne : q.buffers ≠ [] := by intro e; simp [e] at tail
      have eq := List.dropLast_concat_getLast ne
      rw [List.getLast?_eq_some_getLast ne, Option.some.injEq] at tail
      rw [tail] at eq
      simp [Pipe.merge, List.getLast?_eq_some_getLast ne, tail]
      conv => rhs; rw [← eq]
      simp

end ProvableZdr.Llama2c.Pipe
