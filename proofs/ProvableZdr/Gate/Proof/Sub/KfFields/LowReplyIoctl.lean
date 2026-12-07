import ProvableZdr.Gate.Proof.Sub.KfFields.LowReplyTransfers

namespace ProvableZdr.Gate.Proof.Sub.KfFields.LowReply
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls CallSetup Cut.LowResume

theorem ioctl {P : Nat → Prop} {k raw answers cpu r} (pk : PrefixData k) (floor : Floor0 k)
    (site : Transfers.IoctlSite (raw.arg1.setWidth 32).toNat k)
    (writes : k.current ≠ some pid1 ∨ PrefixTransfers.NsmWriteDisjoint P k raw.arg3)
    (ran : Syscalls.execute k 16 raw answers cpu = .ok r) : BodyResult r.kernel := by
  let args := Ioctl.Arguments.decode raw
  apply dispatch (handler := fun a => growingStacks (Ioctl.execute (Ioctl.Arguments.decode a))) rfl _ ran
  intro out last wrapped
  refine growing_start (ctx := ⟨k, answers, [], none, cpu⟩) ((privconst% ProvableZdr.Gate.Proof.Machine.PrefixTransfers
    ProvableZdr.Gate.Proof.PrefixTransfers.ioctlBody_start) P k.current args) ?_ ?_ pk rfl ⟨site, writes⟩ floor wrapped
  · exact fun _ _ _ _ _ _ data h grow => (privconst% ProvableZdr.Gate.Proof.Machine.PrefixTransfers
      ProvableZdr.Gate.Proof.PrefixTransfers.IoctlInv.grow) data h grow
  intro ctx next value pk hc hinv ran
  unfold Ioctl.execute at ran
  have ran := Transfers.run_get_bind ran; dsimp only at ran
  obtain ⟨table, c1, r1, ran⟩ := run_bind_ok ran
  obtain ⟨rfl, hft⟩ := Transfers.run_getFileTable r1
  obtain ⟨d, c2, r2, ran⟩ := run_bind_ok ran
  have eq2 := Walk.Reads.descriptor _ _ _ r2
  cases d with
  | none => cases ran; rw [eq2]; exact Space0Layout.refl _
  | some d =>
    have num := Transfers.run_descriptorContext r2
    have kind := hinv.1 table d.entry d.openFile hft (num ▸ d.descriptorPresent) d.openFilePresent
    dsimp only at ran
    -- lean-x86: `Ioctl.execute` goes straight to `FileOperations.ioctl`, which checks
    -- `O_PATH` per target.
    unfold LinuxUser.Syscalls.Files.FileOperations.ioctl at ran
    rcases kind with ⟨node, eq⟩ | ⟨pipe, eq⟩
    · simp only [eq] at ran
      split at ran
      · cases ran; rw [eq2]; exact Space0Layout.refl _
      · unfold DriverFile.ioctl at ran
        rw [StateT.run_map] at ran
        cases hnsm : (Nsm.ioctl (BitVec.setWidth 64 args.request) args.argument).run c2 with
        | error _ => rw [hnsm] at ran; cases ran
        | ok pair =>
          rw [hnsm] at ran; cases ran
          have res := ((privconst% ProvableZdr.Gate.Proof.Machine.PrefixTransfers
              ProvableZdr.Gate.Proof.PrefixTransfers.nsmIoctl_start) P k.current (BitVec.setWidth 64 args.request) args.argument (eq2 ▸ pk) (eq2 ▸ hc) (eq2 ▸ hinv.2)).1 hnsm
          rw [eq2] at res
          exact res.2.2.1
    · simp only [eq] at ran
      split at ran <;> cases ran
      rw [eq2]; exact Space0Layout.refl _

end ProvableZdr.Gate.Proof.Sub.KfFields.LowReply
