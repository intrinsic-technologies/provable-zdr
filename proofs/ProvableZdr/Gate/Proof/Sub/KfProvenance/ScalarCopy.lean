import ProvableZdr.Gate.Contracts.Attempt.Wait
import ProvableZdr.Gate.Contracts.Sink.Read

/-! The pipe read's one-buffer copy. On lean-x86 it is `Contracts.Sink.scatterRead` (see
`LinuxLemmas.PipeRead`): the reply's count, a scatter of that prefix through `writeUserBytesEnd`, and the
bound. These lemmas are the old ones about `scatterWithCount`, restated over that composite. -/

namespace ProvableZdr.Gate.Proof.Sub.HandlerWalks
open LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files
open Contracts

private theorem ok_bind {α β : Type} (x : α) (f : α → Except Stop β) :
    (Except.ok x >>= f) = f x := rfl

private theorem error_bind {α β : Type} (e : Stop) (f : α → Except Stop β) :
    (Except.error e >>= f) = Except.error e := rfl

private theorem range_of_positive_write {ctx last : Context} {addr : BitVec 64} {bytes n ended}
    (pos : 0 < n) (run : (writeUserBytesEnd addr bytes n true).run ctx = .ok (ended,last)) :
    addr.toNat + bytes.length ≤ AddressSpace.userAddressLimit := by
  cases good : AddressSpace.isUserRange addr.toNat bytes.length with
  | true =>
    simp only [AddressSpace.isUserRange, Bool.and_eq_true, decide_eq_true_eq] at good
    omega
  | false =>
    unfold writeUserBytesEnd at run
    simp only [good, Bool.not_true, Bool.false_or, Bool.and_false, Bool.false_eq_true, ite_false,
      pure_bind, StateT.run_bind, StateT.run_get, Bool.not_false, Bool.and_true, Bool.or_true,
      ite_true, bne_iff_ne] at run
    cases sp : getAddressSpace.run ctx with
    | error e => rw [sp] at run; contradiction
    | ok pair =>
      obtain ⟨space, next⟩ := pair
      simp only [sp, ok_bind, ite_eq_left (Nat.ne_of_gt pos)] at run
      contradiction

/-- Inside the user range, `writeUserBytesEnd` stores the counted prefix (the old
`Wire.ScatterReadback.counted_copy`, whose body is now `writeUserBytesEnd`'s). -/
private theorem end_copy {ctx last : Context} {address : BitVec 64} {bytes n ended}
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
  try dsimp only at tail
  obtain ⟨_,intermediate,_,store⟩ := Attempt.run_bind_ok tail
  obtain ⟨_,endCtx,set,done_⟩ := Attempt.run_bind_ok store
  cases done_
  rw [Attempt.setKernel_run set,← same]
  exact copy

/-- A one-buffer scatter of nonempty bytes that fit is that buffer's `writeUserBytesEnd`. -/
private theorem one_buffer {ctx last : Context} {a len : Nat} {bytes : List UInt8} {n : Nat}
    {ended : CopyEnd} (fits : bytes.length ≤ len) (nonempty : bytes.isEmpty = false)
    (bounded : n ≤ bytes.length)
    (run : (scatterWithCount [⟨a,len⟩] bytes n).run ctx = .ok (ended,last)) :
    ∃ e, (writeUserBytesEnd (BitVec.ofNat 64 a) bytes n true).run ctx = .ok (e,last) := by
  have pos : bytes.length ≠ 0 := by simpa using nonempty
  have ne : bytes ≠ [] := by simpa using nonempty
  have cap : len ≠ 0 := by omega
  cases written : (writeUserBytesEnd (BitVec.ofNat 64 a) bytes n true).run ctx with
  | error err =>
    simp [scatterWithCount, StateT.run_bind, ok_bind, error_bind, List.forIn_cons, Nat.min_eq_right fits,
      Nat.min_eq_left bounded, ne, cap, written] at run
  | ok pair =>
    obtain ⟨e, mid⟩ := pair
    refine ⟨e, ?_⟩
    cases e <;>
      simp [scatterWithCount, StateT.run_bind, ok_bind, List.forIn_cons, Nat.min_eq_right fits,
        Nat.min_eq_left bounded, ne, cap, written] at run <;>
      first | (obtain ⟨-, rfl⟩ := run; rfl) | (cases run; rfl) | (subst run; rfl)

private theorem readCount_kernel {ctx mid : Context} {n : Nat}
    (ran : readCount.run ctx = .ok (n,mid)) : mid.kernel = ctx.kernel := by
  obtain ⟨k,answers,events,growths,cpu⟩ := ctx
  cases answers with
  | nil => cases ran
  | cons a rest => cases a <;> (cases ran; try rfl)

private theorem scalar_counted {ctx last : Context} {a len : Nat} {bytes : List UInt8} {copied : Nat}
    (fits : bytes.length ≤ len) (lo : a < 2^64)
    (possible : a + len ≤ AddressSpace.userAddressLimit ∨ 0 < copied)
    (run : (Sink.scatterRead [⟨a,len⟩] bytes).run ctx = .ok (copied,last)) :
    (bytes = [] ∧ copied = 0 ∧ last.kernel = ctx.kernel) ∨
      copied ≤ bytes.length ∧ a + bytes.length ≤ AddressSpace.userAddressLimit ∧
      ctx.kernel.copyToUser a (bytes.take copied) = some last.kernel := by
  simp only [Sink.scatterRead, StateT.run_bind] at run
  cases rc : readCount.run ctx with
  | error err => rw [rc] at run; contradiction
  | ok pair =>
  obtain ⟨n, withCount⟩ := pair
  rw [rc, ok_bind] at run
  have same : withCount.kernel = ctx.kernel := readCount_kernel rc
  cases sc : (scatterWithCount [⟨a,len⟩] bytes n).run withCount with
  | error err => rw [Sink.discard_run_error sc] at run; contradiction
  | ok pair =>
  obtain ⟨ended, after⟩ := pair
  rw [Sink.discard_run sc, ok_bind] at run
  by_cases bounded : n ≤ bytes.length
  case neg => rw [Sink.ofCount_run_over bounded] at run; contradiction
  rw [Sink.ofCount_run bounded, ok_bind] at run
  obtain ⟨e1, e2⟩ := Prod.mk.inj (Except.ok.inj run)
  subst e1 e2
  cases empty : bytes.isEmpty with
  | true =>
    have nil := List.isEmpty_iff.mp empty
    subst bytes
    have none_ : (scatterWithCount [⟨a,len⟩] ([] : List UInt8) n).run withCount =
        .ok (.completed, withCount) := by
      simp [scatterWithCount, StateT.run_bind, ok_bind, List.forIn_cons] <;> rfl
    rw [none_] at sc
    cases sc
    exact .inl ⟨rfl, Nat.le_zero.mp bounded, same⟩
  | false =>
    obtain ⟨e, written⟩ := one_buffer fits empty bounded sc
    have cast : (BitVec.ofNat 64 a).toNat = a := by simp [Nat.mod_eq_of_lt lo]
    have access : (BitVec.ofNat 64 a).toNat + bytes.length ≤ AddressSpace.userAddressLimit := by
      rcases possible with range | positive
      · rw [cast]; omega
      · exact range_of_positive_write positive written
    have copy := end_copy access written
    rw [same, cast] at copy
    rw [cast] at access
    exact .inr ⟨bounded, access, copy⟩

/-- A one-buffer scatter returns the number of bytes it actually copied, including
a short copy that ended in a fault. -/
theorem scalar_copy_count {ctx last : Context} {a len : Nat} {bytes : List UInt8} {copied : Nat}
    (fits : bytes.length ≤ len) (range : a + len ≤ AddressSpace.userAddressLimit)
    (run : (Sink.scatterRead [⟨a,len⟩] bytes).run ctx = .ok (copied,last)) :
    (bytes = [] ∧ copied = 0 ∧ last.kernel = ctx.kernel) ∨
      copied ≤ bytes.length ∧ ctx.kernel.copyToUser a (bytes.take copied) = some last.kernel := by
  have lo : a < 2^64 := by change a + len ≤ 140737488351232 at range; omega
  exact (scalar_counted fits lo (.inl range) run).imp_right fun ⟨bound, _, store⟩ => ⟨bound, store⟩

/-- A positive scatter checks the address range of the bytes supplied by the pipe,
even when the caller requested a larger buffer. -/
theorem positive_scalar_copy {ctx last : Context} {address : BitVec 64} {len copied : Nat}
    {bytes : List UInt8} (fits : bytes.length ≤ len) (positive : 0 < copied)
    (run : (Sink.scatterRead [⟨address.toNat,len⟩] bytes).run ctx = .ok (copied,last)) :
    copied ≤ bytes.length ∧ address.toNat + bytes.length ≤ AddressSpace.userAddressLimit ∧
      ctx.kernel.copyToUser address.toNat (bytes.take copied) = some last.kernel := by
  exact (scalar_counted fits address.isLt (.inr positive) run).resolve_left fun ⟨_, zero, _⟩ => by omega

end ProvableZdr.Gate.Proof.Sub.HandlerWalks
