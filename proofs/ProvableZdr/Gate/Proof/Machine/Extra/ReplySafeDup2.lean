import ProvableZdr.Gate.Proof.Machine.Extra.ReplySafeDescriptor
import ProvableZdr.Gate.Proof.Machine.Extra.ChildDupReply

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs Syscalls Walk Transfers
open LinuxUser.Syscalls.Files

private theorem replacementValue {old new flag : _} {c last : Context} {v : BitVec 64}
    (normal : Errno.restartCode? ((BitVec.ofNat 32 new).signExtend 64) = none)
    (ran : (DescriptorReplacement.execute old new flag).run c = .ok (v, last)) :
    Errno.restartCode? v = none := by
  rw [DescriptorReplacement.execute_eq] at ran
  unfold DescriptorReplacement.executeE at ran
  have tail := run_get_bind ran
  dsimp only at tail
  obtain ⟨table, _, _, tail⟩ := run_bind_ok tail
  obtain ⟨_, _, _, tail⟩ := run_bind_ok tail
  split at tail
  · cases tail; decide
  obtain ⟨desc, _, _, tail⟩ := run_bind_ok tail
  cases desc with
  | none => cases tail; decide
  | some d =>
    dsimp only at tail
    obtain ⟨replaced, _, _, tail⟩ := run_bind_ok tail
    split at tail
    · cases tail; decide
    obtain ⟨_, _, _, tail⟩ := run_bind_ok tail
    obtain ⟨caller, _, _, tail⟩ := run_bind_ok tail
    obtain ⟨choice, _, _, tail⟩ := run_bind_ok tail
    cases eff : DescriptorReplacement.effectE c.kernel caller d replaced new flag choice with
    | error why =>
      rw [eff] at tail
      repeat' first | (cases tail; done) | split at tail
    | ok pair =>
      obtain ⟨effect, es⟩ := pair
      rw [eff] at tail
      have value : v = effect.value := by
        repeat' first | (cases tail; rfl) | (cases tail; done) | split at tail
      rw [value]
      cases choice <;> simp only [DescriptorReplacement.effectE] at eff
      case growthFailed => cases eff; cases (‹FileTable.GrowthError›) <;> dsimp only [Effect.returning] <;> decide
      case busy => cases eff; dsimp only [Effect.returning]; decide
      all_goals
        cases installed : DescriptorReplacement.installE c.kernel caller d replaced new flag with
        | error why => rw [installed] at eff; contradiction
        | ok pair => obtain ⟨k, events⟩ := pair; rw [installed] at eff; cases eff; exact normal

/-- The three measured dup2 calls target the child's standard descriptors.
Their ordinary returns preserve the task table even when replacing a live slot. -/
theorem dup2Completed : Completed 33 := by
  intro h s w tid answers r inv src call pending turn nr ran ready nonrestore check
  have child : tid ≠ pid1 := by
    rintro rfl
    obtain ⟨_, found, phase⟩ := pendingSyscall_lookup call
    obtain ⟨_, _, regs, _⟩ := src.machine.pid1Ctx.pending found phase
    have allowed := regs.allowed
    rw [nr] at allowed
    exact (by decide : (33 : Nat) ∉ _) allowed
  have pre : childExecutable s tid ≠ some 4 := by
    intro image
    unfold childExecutable at image
    simp [engineTurn, actor, call.selected, child, image] at turn
  let raw := Engine.syscallArguments call.entry.context
  let args := Dup2.Arguments.decode raw
  obtain ⟨j, small, source, dest⟩ : ∃ j : Nat, j < 3 ∧ args.oldDescriptor.toNat = dup2Src j ∧
      args.newDescriptor.toNat = j := by
    rcases (src.child inv).dup2 tid child call pre nr with ⟨a, b, _⟩ | ⟨a, b | b⟩
    · exact ⟨0, by decide, a, b⟩
    · exact ⟨1, by decide, a, b⟩
    · exact ⟨2, by decide, a, b⟩
  have different : args.oldDescriptor ≠ args.newDescriptor := by
    intro eq
    have bad := source.symm.trans ((congrArg BitVec.toNat eq).trans dest)
    unfold dup2Src at bad
    split at bad <;> omega
  obtain ⟨v, mid, _, _, body, returned, _, _⟩ := ProvableZdr.Gate.Proof.Files.dispatch_return
    (body := fun a => Dup2.execute (.decode a)) rfl ran
  change (Dup2.execute args).run _ = _ at body
  simp only [Dup2.execute, different, ite_false] at body
  have ordinary : Errno.restartCode? v = none := by
    apply replacementValue _ body
    rw [dest]
    have casesJ : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases casesJ with rfl | rfl | rfl <;> decide
  obtain ⟨z, out, effects⟩ := ChildTrack.dup2_dispatch_result src.machine.pid1.noKvm src.machine.sockets
    small source dest ran
  apply childDescriptorReturn src call child returned ordinary
  · rcases effects with ⟨_, same⟩ | ⟨_, _, caller, _, _, _, _, same | ⟨fd, es, released⟩⟩
    · exact same ▸ call.selected
    · rw [same]; exact call.selected
    · exact (Quiet.releaseChecked (k := s.external.modifyFileTable caller.fileTable _) src.machine.sockets released).current.trans call.selected
  all_goals rcases effects with ⟨_, same⟩ | ⟨_, placed⟩
  all_goals first
    | (rw [same])
    | exact (ChildTrack.DupMemory.replaced src.machine.pid1.noKvm src.machine.sockets placed).tasks
    | exact (ChildTrack.DupMemory.replaced src.machine.pid1.noKvm src.machine.sockets placed).processes

end ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases
