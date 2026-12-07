import ProvableZdr.Gate.Proof.Sub.Pid1Entries.CatalogIODispatch
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.CatalogRegularIO
import ProvableZdr.Gate.Proof.Machine.Extra.IoFrames.ReadvBody

namespace ProvableZdr.Gate.Proof.Pid1Entries.FsContexts.Catalog
open Spec Spec.Gate LinuxUser LinuxUserProofs Syscalls
open Extra.KernelStop.IoFrames

private theorem readvBody {c last : Context} {out} (args : Files.Readv.Arguments)
    (target : ReadFd args.descriptor.toNat c.kernel)
    (prior : RetryIO.StateAt c.kernel c.kernel)
    (ran : (Files.Readv.execute args).run c = .ok (out,last)) : Same c.kernel last.kernel := by
  unfold Files.Readv.execute at ran
  have tail := Transfers.run_get_bind ran
  dsimp only at tail
  obtain ⟨table, c1, ft, tail⟩ := run_bind_ok tail
  obtain ⟨startEq, found⟩ := Transfers.run_getFileTable ft
  subst c1
  obtain ⟨space, c2, sp, tail⟩ := run_bind_ok tail
  obtain ⟨d, c3, fd, tail⟩ := run_bind_ok tail
  have kernel := (ProvableZdr.Gate.Proof.Walk.Reads.descriptor _ _ _ fd).trans
    (ProvableZdr.Gate.Proof.Walk.Reads.space sp)
  cases d with
  | none => cases tail; exact kernel ▸ rfl
  | some d =>
    dsimp only at tail
    have nr := Transfers.run_descriptorContext fd
    have kind := target table d.entry d.openFile found (nr ▸ d.descriptorPresent) d.openFilePresent
    obtain ⟨choice,c4,checked,tail⟩ := run_bind_ok tail
    have same : c4.kernel = c.kernel := (Transfers.checkedReadVector _ _ checked).trans kernel
    cases choice with
    | error e => cases tail; exact same ▸ rfl
    | ok _ =>
      change (Files.FileOperations.readv d space args.vector args.count).run c4 = .ok (out,last) at tail
      unfold Files.FileOperations.readv at tail
      rcases kind with ⟨p,pipe⟩ | ⟨ino,file⟩
      · rw [pipe] at tail
        exact (pipeVector _ _ _ _ _ false (same ▸ prior) tail).1
      · rw [file] at tail
        exact mapSame _ (regularReadv rfl d _ _ _) (same ▸ rfl) tail

theorem readv (q : FsContext → Prop) : RawRows q [19] := by
  intro h s w tid answers r call _ src _ member ran all
  have number := List.mem_singleton.mp member
  obtain ⟨child, engine⟩ := engine_of_readv src.machine call number
  have target := engine_read_fd src.machine child engine call (.inr number)
  rw [BitVec.eq_of_toNat_eq (y := 19#64) number] at ran
  apply of_table_eq _ all
  exact ioDispatch (op := fun a => Files.Readv.execute (.decode a)) src.machine rfl target
    (fun _ id start n perm kind held => held.grow id start n perm kind)
    (fun fd prior run => readvBody _ fd prior run) ran

end ProvableZdr.Gate.Proof.Pid1Entries.FsContexts.Catalog
