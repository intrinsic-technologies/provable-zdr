import ProvableZdr.Gate.Contracts.Wire.ReadbackPages

namespace ProvableZdr.Gate.Contracts.Wire
open LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files

/-- A copy-out that `access_ok` admits stores exactly the prefix the reply counts. -/
theorem ended_copy {ctx last : Context} {address : BitVec 64} {bytes n ended}
    (range : address.toNat + bytes.length ≤ AddressSpace.userAddressLimit)
    (run : (writeUserBytesEnd address bytes n true).run ctx = .ok (ended,last)) :
    ctx.kernel.copyToUser address.toNat (bytes.take n) = some last.kernel := by
  have start : address.toNat ≤ Memory.Range.taskSize := Nat.le_trans (Nat.le_add_right ..) range
  have good : AddressSpace.isUserRange address.toNat bytes.length = true := by
    simp only [AddressSpace.isUserRange,Bool.and_eq_true,decide_eq_true_eq]; exact ⟨start,by omega⟩
  unfold writeUserBytesEnd at run
  simp only [start,good,decide_true,Bool.not_true,Bool.false_or,Bool.and_true,ite_true] at run
  obtain ⟨_,mid,checked,rest⟩ := Attempt.run_bind_ok run
  have same := Attempt.checkUserAccess_keeps _ _ _ _ _ _ checked
  rw [StateT.run_bind,StateT.run_get,pure_bind] at rest
  obtain ⟨space,next,look,tail⟩ := Attempt.run_bind_ok rest
  dsimp only at tail
  have inBounds : ¬ address.toNat > Memory.Range.taskSize := Nat.not_lt_of_ge start
  simp only [inBounds,decide_false,Bool.and_false,Bool.or_self,Bool.false_eq_true,
    ite_false] at tail
  split at tail <;> try contradiction
  split at tail <;> try contradiction
  rename_i copied copy
  obtain ⟨_,intermediate,_,store⟩ := Attempt.run_bind_ok tail
  obtain ⟨_,endCtx,set,done_⟩ := Attempt.run_bind_ok store
  cases done_
  rw [Attempt.setKernel_run set,← same]
  exact copy

private theorem take_min_length (bytes : List UInt8) (n : Nat) :
    bytes.take (min n bytes.length) = bytes.take n := by
  by_cases le : n ≤ bytes.length
  · rw [Nat.min_eq_left le]
  · rw [Nat.min_eq_right (by omega), List.take_length, List.take_of_length_le (by omega)]

/-- One buffer that holds all of a nonempty `bytes`: the scatter is that buffer's one copy. -/
theorem scatter_single {ctx : Context} {a len n : Nat} {bytes : List UInt8}
    (fits : bytes.length ≤ len) (nonempty : bytes.isEmpty = false) :
    (scatterWithCount [⟨a,len⟩] bytes n).run ctx =
      (writeUserBytesEnd (BitVec.ofNat 64 a) bytes (min n bytes.length) true).run ctx := by
  have pos : (bytes.length == 0) = false := by
    have : bytes.length ≠ 0 := by simpa using nonempty
    simpa only [beq_eq_false_iff_ne] using this
  unfold scatterWithCount
  simp only [List.forIn_cons, List.forIn_nil, nonempty, Bool.false_eq_true, ↓reduceIte,
    Nat.min_eq_right fits, pos, List.take_length, List.drop_length, StateT.run_bind]
  cases h : (writeUserBytesEnd (BitVec.ofNat 64 a) bytes (min n bytes.length) true).run ctx with
  | error e => rfl
  | ok p =>
    obtain ⟨ended, mid⟩ := p
    cases ended <;> simp <;> rfl

/-- For the gate's one-buffer read, a nonempty scatter stores exactly the prefix
the reply counts. -/
theorem scalar_scatter_copy {ctx last : Context} {a len n : Nat} {bytes : List UInt8} {ended : CopyEnd}
    (fits : bytes.length ≤ len) (range : a + len ≤ AddressSpace.userAddressLimit)
    (nonempty : bytes.isEmpty = false)
    (run : (scatterWithCount [⟨a,len⟩] bytes n).run ctx = .ok (ended,last)) :
    ctx.kernel.copyToUser a (bytes.take n) = some last.kernel := by
  rw [scatter_single fits nonempty] at run
  have lo : a < 2^64 := by change a + len ≤ 140737488351232 at range; omega
  have cast : (BitVec.ofNat 64 a).toNat = a := by simp [Nat.mod_eq_of_lt lo]
  have access : (BitVec.ofNat 64 a).toNat + bytes.length ≤ AddressSpace.userAddressLimit := by
    rw [cast]; omega
  have copy := ended_copy access run
  rwa [cast, take_min_length] at copy

/-- The readable part of the scalar buffer at an intermediate queue position. -/
def ReadablePrefix (k : KernelData) (sid : AddressSpaceId) (base n : Nat) : Prop :=
  ∀ i < n, MappedRead k sid ((base + i) / BackingStore.pageSize)

structure ScalarQueueCursor (it : SocketTransfer) (k : KernelData) (base : Nat) (t : LinuxUser.Task) : Prop where
  current : k.currentTask? = some t
  buffer : it.buffers = [⟨base+it.completed,it.remaining⟩]
  range : base + it.completed + it.remaining ≤ AddressSpace.userAddressLimit
  pages : ReadablePrefix k t.space base it.completed

private theorem copy_readable {k u : KernelData} {it base t bytes}
    (before : ScalarQueueCursor it k base t) (copy : k.copyToUser (base + it.completed) bytes = some u) :
    u.currentTask? = some t ∧ ReadablePrefix u t.space base (it.completed + bytes.length) := by
  have tables := (Attempt.copyToUser_frame copy).1
  have task : u.currentTask? = some t := by
    have tasks : u.task? = k.task? := by
      funext tid
      simp only [KernelData.task?,tables.tasks]
    simpa only [KernelData.currentTask?,tasks,tables.current] using before.current
  refine ⟨task,?_⟩
  obtain ⟨who,found,pages⟩ := copyToUser_readable copy
  cases Option.some.inj (found.symm.trans before.current)
  intro i hi
  by_cases earlier : i < it.completed
  · exact copyToUser_keeps_readable copy _ _ (before.pages i earlier)
  · have inside := pages (i-it.completed) (by omega)
    simpa only [show base+it.completed+(i-it.completed) = base+i by omega] using inside

/-- Every byte a completed receive counts has a readable post-state page,
including the bytes before the transfer's start. -/
theorem QueueCopied.readable {id peer q msg it ctx last rest after base t}
    (copies : QueueCopied id peer q msg it ctx last rest after)
    (cursor : ScalarQueueCursor it ctx.kernel base t) :
    ReadablePrefix after.kernel t.space base last.completed := by
  cases copies with
  | copy short count copy =>
    rw [cursor.buffer] at copy
    have len : (msg.take (min it.remaining msg.length)).length = min it.remaining msg.length := by
      simp only [List.length_take]; omega
    have nonempty : (msg.take (min it.remaining msg.length)).isEmpty = false := by
      cases h : (msg.take (min it.remaining msg.length)).isEmpty
      · rfl
      · have := List.isEmpty_iff.mp h
        rw [this] at len
        exact absurd len.symm (by simpa using short)
    have written := scalar_scatter_copy (by rw [len]; exact Nat.min_le_left ..) cursor.range nonempty copy
    rw [List.take_take, Nat.min_self] at written
    have pages := (copy_readable cursor written).2
    rw [len] at pages
    simpa only [advance,ReadablePrefix,MappedRead,KernelData.space?,queuedState,
      KernelData.modifySocket] using pages

end ProvableZdr.Gate.Contracts.Wire
