import ProvableZdr.Gate.Proof.Machine.ChildTransfers

namespace ProvableZdr.Gate.Proof.Procs.TransferCall
open LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files LinuxUserProofs

/-- An imported vector has the total and valid user ranges recorded by pipe waits. -/
structure ValidIovecs (iter : ImportedIovecs) : Prop where
  total : iter.request = (iter.buffers.map (·.length)).sum
  ranges : ∀ b ∈ iter.buffers, AddressSpace.isUserRange b.address b.length = true

local macro "clamp" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `LinuxUser.Syscalls.Files.Iovec `LinuxUser.Syscalls.Files.clampIovecs))

private theorem clamped {iter : ImportedIovecs} (buffers reversed : List Iovec) (n : Nat)
    (total : n = (reversed.map (·.length)).sum)
    (ranges : ∀ b ∈ reversed, AddressSpace.isUserRange b.address b.length = true)
    (ok : clamp buffers n reversed = .ok iter) : ValidIovecs iter := by
  induction buffers generalizing n reversed with
  | nil =>
    cases ok
    refine ⟨?_, ?_⟩
    · simpa [List.map_reverse] using total
    · simpa using ranges
  | cons b bs ih =>
    revert ok
    run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
      `LinuxUser.Syscalls.Files.Iovec `LinuxUser.Syscalls.Files.clampIovecs))))
    intro ok
    cases valid : AddressSpace.isUserRange b.address b.length with
    | false => simp [valid] at ok <;> cases ok
    | true =>
      simp only [valid] at ok
      apply ih _ _ _ _ ok
      · simp [total, Nat.add_comm]
      · intro q mem
        rcases List.mem_cons.mp mem with rfl | existing
        · simp only [AddressSpace.isUserRange, Bool.and_eq_true, decide_eq_true_eq] at valid ⊢
          exact ⟨valid.1, Nat.le_trans (Nat.min_le_left ..) valid.2⟩
        · exact ranges q existing

private theorem ofImport {buffers : List Iovec} {iter : ImportedIovecs}
    (ok : importIovecs buffers = .ok iter) : ValidIovecs iter := by
  unfold importIovecs at ok
  split at ok
  · rename_i b
    cases valid : AddressSpace.isUserRange b.address (min b.length maxRwCount) with
    | false => simp [valid] at ok <;> cases ok
    | true =>
      simp only [valid] at ok
      cases ok
      exact ⟨by simp, by simpa using valid⟩
  · exact clamped _ [] 0 rfl (by simp) ok

theorem imported {ctx last : Context} {address count iter}
    (ran : (importUserIovecs address count).run ctx = .ok (.imported iter, last)) :
    ValidIovecs iter ∧ 0 < iter.request := by
  unfold importUserIovecs at ran
  split at ran <;> first | (cases ran; done) | skip
  split at ran <;> first | (cases ran; done) | skip
  obtain ⟨allocation, c, _, tail⟩ := run_bind_ok ran
  cases allocation <;> first | (cases tail; done) | skip
  obtain ⟨copied, mid, _, one⟩ := run_bind_ok tail
  cases copied <;> first | (cases one; done) | skip
  dsimp only at one
  split at one <;> first | (cases one; done) | skip
  rename_i vec ok
  split at one <;> first | (cases one; done) | skip
  cases one
  exact ⟨ofImport ok, by omega⟩

end ProvableZdr.Gate.Proof.Procs.TransferCall
