import LinuxUser.Pipe

namespace ProvableZdr.Gate.Contracts.Sink
open LinuxUser

/-- The unread suffix is independent of page boundaries and the recycled-page cache. -/
theorem consume_bytes (pipe : Pipe) (n : Nat) :
    (pipe.consume n).buffers.flatMap Pipe.Buffer.bytes =
      (pipe.buffers.flatMap Pipe.Buffer.bytes).drop n := by
  change ((Pipe.consume.go pipe.buffers n).flatMap _) = _
  generalize pipe.buffers = bs
  induction bs generalizing n with
  | nil => simp [Pipe.consume.go]
  | cons b bs ih =>
    by_cases h : b.bytes.length ≤ n
    · simp [Pipe.consume.go, h, ih, List.drop_append, List.drop_eq_nil_of_le h]
    · simp [Pipe.consume.go, h, List.drop_append_of_le_length (Nat.le_of_lt (Nat.lt_of_not_ge h))]

/-- On a short copy the kernel returns only complete buffer shares, even if more
bytes reached user memory. These bytes all occur in the copied prefix. -/
theorem consumedLength_bounds (pipe : Pipe) (count copied : Nat) :
    pipe.consumedLength count copied ≤ min count copied := by
  unfold Pipe.consumedLength
  generalize pipe.buffers = bs
  induction bs generalizing count copied with
  | nil => simp [Pipe.consumedLength.go]
  | cons b bs ih =>
    simp only [Pipe.consumedLength.go]
    split
    · omega
    · have := ih (count - min b.bytes.length count) (copied - min b.bytes.length count)
      omega

/-- The bytes reported by one read followed by the new queue reconstruct the old queue.
The copy can stop in the middle of a buffer. -/
theorem consumed_prefix_append (pipe : Pipe) (count copied : Nat) :
    ((pipe.peek count).take copied).take (pipe.consumedLength count copied) ++
        (pipe.consume (pipe.consumedLength count copied)).buffers.flatMap Pipe.Buffer.bytes =
      pipe.buffers.flatMap Pipe.Buffer.bytes := by
  have bound := consumedLength_bounds pipe count copied
  simp only [Pipe.peek, List.take_take, consume_bytes]
  rw [Nat.min_eq_left (by omega), List.take_append_drop]

end ProvableZdr.Gate.Contracts.Sink
