import ProvableZdr.Gate.Proof.Machine.Extra.IoFrames.ReadvBody

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.IoFrames
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open Quiet.Handlers

theorem read_body {c last : Context} {out} (args : Files.Read.Arguments)
    (target : ReadFd args.descriptor.toNat c.kernel)
    (ran : (Files.Read.execute args).run c = .ok (out,last)) : TransferFrame c.kernel last.kernel := by
  unfold Files.Read.execute at ran
  have tail := Transfers.run_get_bind ran
  dsimp only at tail
  obtain ⟨table, c1, ft, tail⟩ := Walk.run_bind_ok tail
  obtain ⟨startEq, found⟩ := Transfers.run_getFileTable ft
  subst c1
  obtain ⟨space, c2, sp, tail⟩ := Walk.run_bind_ok tail
  obtain ⟨d, c3, fd, tail⟩ := Walk.run_bind_ok tail
  have kernel := (ProvableZdr.Gate.Proof.Walk.Reads.descriptor _ _ _ fd).trans
    (ProvableZdr.Gate.Proof.Walk.Reads.space sp)
  cases d with
  | none => cases tail; exact kernel ▸ TransferFrame.refl _
  | some d =>
    dsimp only at tail
    have nr := Transfers.run_descriptorContext fd
    have kind := target table d.entry d.openFile found (nr ▸ d.descriptorPresent) d.openFilePresent
    obtain ⟨choice,c4,checked,tail⟩ := Walk.run_bind_ok tail
    have same : c4.kernel = c.kernel := (Transfers.checkedRead _ _ _ _ checked).trans kernel
    cases choice with
    | error e => cases tail; exact same ▸ TransferFrame.refl _
    | ok access =>
      change (Files.FileOperations.read d space args.buffer args.count access).run c4 = .ok (out,last) at tail
      unfold Files.FileOperations.read at tail
      rcases kind with ⟨p,pipe⟩ | ⟨ino,file⟩
      · split at tail <;> try (rename_i tag; rw [pipe] at tag; contradiction)
        exact same ▸ ReadOperations.pipeRead _ _ _ _ _ tail
      · split at tail <;> try (rename_i tag; rw [file] at tag; contradiction)
        exact (ReadOperations.regularRead (TransferFrame.refl _) d _ _ _)
          (same ▸ TransferFrame.refl _) tail

end ProvableZdr.Gate.Proof.Extra.KernelStop.IoFrames
