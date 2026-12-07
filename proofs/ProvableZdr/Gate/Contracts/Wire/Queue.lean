import ProvableZdr.Gate.Contracts.Wire.Vsock
import ProvableZdr.Gate.Contracts.Attempt.Wait

/-! The queued half of an AF_VSOCK receive (`Vsock.receive`).

The stream queue holds bytes. One receive takes the bytes that fit (`min it.remaining
msg.length`) with a single `scatterWithCount`, whose copied count is the reply's `.value`
answer. The receive is accepted only in two cases. Either the whole take is copied and leaves the
queue (`QueueCopied`), or the copy faults before its first byte and the queue is unchanged
(`QueueFault`). A count in between is a gap or an environment stop. -/

namespace ProvableZdr.Gate.Contracts.Wire
open LinuxUser LinuxUser.Socket LinuxUser.Syscalls LinuxUser.Syscalls.Socket

def queuedState (k : KernelData) (id : SocketId) (peer : VsockAddress)
    (q : VsockStream) (rest : List UInt8) : KernelData :=
  k.modifySocket id ({· with protocolState := .vsock (.connected peer {q with received := rest})})

/-- `SocketTransfer.advance`, spelled out (the old `Message.advance`). -/
def advance (it : SocketTransfer) (n : Nat) : SocketTransfer :=
  { it with buffers := Files.advanceBuffers it.buffers n
            remaining := it.remaining - n
            completed := it.completed + n }

theorem advance_eq (it : SocketTransfer) (n : Nat) : advance it n = it.advance n := rfl

/-- A receive that copies everything it takes. The reply's count is the whole take, and the
copy is the one `scatterWithCount` of it. The take leaves the queue. -/
inductive QueueCopied (id : SocketId) (peer : VsockAddress) (q : VsockStream) :
    List UInt8 → SocketTransfer → Context → SocketTransfer → List UInt8 → Context → Prop where
  | copy {it : SocketTransfer} {ctx : Context} {msg : List UInt8} {later : List Answer}
      {ended : CopyEnd} {written : Context}
      (short : min it.remaining msg.length ≠ 0)
      (count : ctx.answers = .value (min it.remaining msg.length) :: later)
      (copy : (Files.scatterWithCount it.buffers (msg.take (min it.remaining msg.length))
        (min it.remaining msg.length)).run {ctx with answers := later} = .ok (ended, written)) :
      QueueCopied id peer q msg it ctx (advance it (min it.remaining msg.length))
        (msg.drop (min it.remaining msg.length))
        {written with
          kernel := queuedState written.kernel id peer q (msg.drop (min it.remaining msg.length))}

/-- A receive whose copy faults before its first byte. The reply's count is zero, the copy
passes through `scatterWithCount` with nothing to copy, and the queue keeps every byte. -/
inductive QueueFault (id : SocketId) (peer : VsockAddress) (q : VsockStream) :
    List UInt8 → SocketTransfer → Context → List UInt8 → SocketTransfer → List UInt8 → Context → Prop where
  | fault {it : SocketTransfer} {ctx : Context} {msg : List UInt8} {later : List Answer}
      {ended : CopyEnd} {after : Context}
      (short : min it.remaining msg.length ≠ 0)
      (zero : ctx.answers = .value 0 :: later)
      (failed : (Files.scatterWithCount it.buffers (msg.take (min it.remaining msg.length)) 0).run
        {ctx with answers := later} = .ok (ended, after)) :
      QueueFault id peer q msg it ctx [] it msg after

/-- A completed receive counts the smaller of the request and the queue. The queue keeps the
exact suffix. -/
theorem QueueCopied.account {id peer q msg it ctx last rest after}
    (h : QueueCopied id peer q msg it ctx last rest after) :
    last.completed = it.completed + min it.remaining msg.length ∧ rest = msg.drop it.remaining := by
  cases h with
  | copy short count copy =>
    refine ⟨rfl, ?_⟩
    by_cases fits : it.remaining ≤ msg.length
    · rw [Nat.min_eq_left fits]
    · rw [Nat.min_eq_right (by omega), List.drop_length, List.drop_eq_nil_of_le (by omega)]

theorem readCount_run {ctx mid : Context} {c : Nat} (read : readCount.run ctx = .ok (c, mid)) :
    ∃ later, ctx.answers = .value c :: later ∧ mid = {ctx with answers := later} := by
  unfold readCount at read
  obtain ⟨a, m1, r1, r2⟩ := Attempt.run_bind_ok read
  split at r2
  · cases r2
    unfold readAnswer at r1
    obtain ⟨g, m0, r0, r1⟩ := Attempt.run_bind_ok r1
    cases r0
    split at r1
    · cases r1
    · rename_i answer rest eq
      obtain ⟨_, m2, r3, r4⟩ := Attempt.run_bind_ok r1
      cases r3
      cases r4
      exact ⟨rest, eq, rfl⟩
  · cases r2

/-- An accepted read from a nonempty stream queue either copies all it takes or faults at
byte zero. Both cases record the reply's count and the copy's final context. -/
theorem receive_queue_cases {ctx it id sock peer q out after} (connected : Connected ctx it id sock peer q)
    (resuming : Bool) (opened : (!resuming && q.closing) = false)
    (canRead : (!resuming && sock.shutdown.read) = false) (remaining : it.remaining ≠ 0)
    (nonempty : q.received.isEmpty = false) (ran : (Vsock.receive it resuming).run ctx = .ok (out,after)) :
    (∃ last rest, QueueCopied id peer q q.received it ctx last rest after ∧
      out = .returns (BitVec.ofNat 64 (min it.remaining q.received.length))) ∨
    (∃ copied last rest, QueueFault id peer q q.received it ctx copied last rest after ∧
      out = .returns (if sock.shutdown.read then 0 else Errno.EFAULT.result)) := by
  unfold Vsock.receive at ran
  change (vsockHeld it.file >>= _).run ctx = _ at ran
  rw [StateT.run_bind, connected.held, ok_bind] at ran
  simp only [opened, canRead, Bool.false_or, beq_eq_false_iff_ne.mpr remaining, nonempty,
    Bool.false_eq_true, ↓reduceIte] at ran
  obtain ⟨c, mid, read, ran1⟩ := Attempt.run_bind_ok ran
  clear ran
  obtain ⟨later, answers, rfl⟩ := readCount_run read
  split at ran1
  · obtain ⟨_, _, stop, _⟩ := Attempt.run_bind_ok ran1
    cases stop
  obtain ⟨ended, written, copy, ran2⟩ := Attempt.run_bind_ok ran1
  clear ran1
  have short : min it.remaining q.received.length ≠ 0 := by
    have := List.isEmpty_eq_false_iff.mp nonempty
    have : q.received.length ≠ 0 := by simpa [List.length_eq_zero_iff] using this
    omega
  split at ran2
  · rename_i full
    obtain rfl := beq_iff_eq.mp full
    obtain ⟨_, set, stored, finish⟩ := Attempt.run_bind_ok ran2
    cases stored
    cases finish
    exact .inl ⟨_, _, .copy short answers copy, rfl⟩
  · split at ran2
    · split at ran2 <;>
        (obtain ⟨_, _, stop, _⟩ := Attempt.run_bind_ok ran2; cases stop)
    · rename_i none
      have zero : c = 0 := by simpa using none
      subst zero
      split at ran2 <;> rename_i rd <;> cases ran2 <;>
        exact .inr ⟨[], it, q.received, .fault short answers copy, by simp [rd]⟩

end ProvableZdr.Gate.Contracts.Wire
