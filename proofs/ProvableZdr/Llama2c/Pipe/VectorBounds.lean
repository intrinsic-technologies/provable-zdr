import ProvableZdr.Llama2c.Pipe.Site

namespace ProvableZdr.Llama2c.Pipe

open LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files Composition

private theorem import_two (a b : UserBuffer) :
    let first := min a.length maxRwCount
    let second := min b.length (maxRwCount-first)
    importIovecs [a,b] =
        (if AddressSpace.isUserRange a.address a.length then
          if AddressSpace.isUserRange b.address b.length then .ok ⟨[⟨a.address,first⟩,⟨b.address,second⟩],first+second⟩
          else .error Errno.EFAULT else .error Errno.EFAULT) := by
  intro first second
  change ((do
    unless AddressSpace.isUserRange a.address a.length do throw Errno.EFAULT
    let l := min a.length (maxRwCount-0)
    unless AddressSpace.isUserRange b.address b.length do throw Errno.EFAULT
    let r := min b.length (maxRwCount-(0+l))
    pure (⟨[⟨a.address,l⟩,⟨b.address,r⟩],0+l+r⟩ : ImportedIovecs)) : Except Errno _) = _
  cases ha : AddressSpace.isUserRange a.address a.length <;>
    cases hb : AddressSpace.isUserRange b.address b.length <;>
    simp only [Nat.sub_zero,Nat.zero_add,first,second] <;> rfl

/-- Both raw lengths of an admitted two-entry array pass the signed-length
part of the kernel's physical import before the copy-out selector is read. -/
theorem import_two_signed {raw : List UserBuffer} {io : ImportedIovecs}
    (two : raw.length = 2) (decoded : importIovecs raw = .ok io) : ∀ b ∈ raw, b.length < 2^63 := by
  match raw with
  | [a,b] =>
    have signed (v : UserBuffer) (h : AddressSpace.isUserRange v.address v.length = true) : v.length < 2^63 := by
      have range : v.address ≤ Memory.Range.taskSize ∧ v.length ≤ Memory.Range.taskSize-v.address := by
        simpa [AddressSpace.isUserRange,Memory.Range.taskSize] using h
      exact Nat.lt_of_le_of_lt (Nat.le_trans range.2 (Nat.sub_le ..)) (by decide)
    by_cases ra : AddressSpace.isUserRange a.address a.length = true
    · by_cases rb : AddressSpace.isUserRange b.address b.length = true
      · intro v member
        rcases List.mem_cons.mp member with rfl | later
        · exact signed _ ra
        · obtain rfl := List.mem_singleton.mp later
          exact signed _ rb
      · simp [import_two,ra,rb] at decoded
    · simp [import_two,ra] at decoded
  | [] | [_] | _ :: _ :: _ :: _ => simp at two

/-- For the actual ABI arities, clamping preserves the number of entries and
bounds the decoded iterator by MAX_RW_COUNT, including the special single-entry path. -/
theorem import_bounds {raw : List UserBuffer} {io : ImportedIovecs} (short : raw.length ≤ 2)
    (decoded : importIovecs raw = .ok io) : io.request ≤ maxRwCount ∧ io.buffers.length = raw.length := by
  match raw with
  | [] =>
    change (Except.ok (⟨[],0⟩ : ImportedIovecs) : Except Errno _) = .ok io at decoded
    cases decoded
    exact ⟨Nat.zero_le _,rfl⟩
  | [a] =>
    let n := min a.length maxRwCount
    by_cases valid : AddressSpace.isUserRange a.address n = true
    · simp only [importIovecs, ← show n = min a.length maxRwCount from rfl, valid, ite_true] at decoded
      cases decoded
      exact ⟨Nat.min_le_right ..,rfl⟩
    · simp [importIovecs, ← show n = min a.length maxRwCount from rfl, valid] at decoded
      cases decoded
  | [a,b] =>
    let first := min a.length maxRwCount
    let second := min b.length (maxRwCount-first)
    rw [import_two] at decoded
    split at decoded <;> try contradiction
    split at decoded <;> try contradiction
    cases decoded
    exact ⟨by dsimp [first,second]; omega,rfl⟩
  | a :: b :: c :: rest => simp at short

end ProvableZdr.Llama2c.Pipe
