import ProvableZdr.Gate.Proof.Sub.SealSite.PlainPipeStall
import ProvableZdr.Gate.Proof.Sub.HandlerWalks.ReadReplyStorage

namespace ProvableZdr.Gate.Proof.Sub.SealSite.Plain
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls LinuxUser.Syscalls.Files Contracts

/-- An accepted pipe read goes through this descriptor, with the same pipe ID
that the trace's descriptor lookup records. -/
private theorem descriptor_target {s : KernelState} {t : Task} {fd : Nat} {f id}
    (current : s.external.current = some pid1) (found : s.external.task? pid1 = some t)
    (lookup : descriptorFile? s pid1 fd = some f) (target : f.target = .pipe id)
    {table : FileTable} (tableAt : s.external.currentFileTable? = some table)
    {entry : DescriptorEntry} {opened : OpenFile} (slot : table.descriptors.get? fd = some entry)
    (atFile : s.external.openFiles.openFiles.get? entry.openFileId = some opened) :
    opened.target = .pipe id := by
  have tab : s.external.fileTable? t.fileTable = some table := by
    simpa [KernelData.currentFileTable?,KernelData.currentTask?,current,found] using tableAt
  have other : descriptorFile? s pid1 fd = some opened := by
    simp only [descriptorFile?,found,tab,slot,atFile,Option.bind_eq_bind,Option.bind_some]
  exact (Option.some.inj (other.symm.trans lookup)) ▸ target

/-- First pass of a scalar read after descriptor and VFS checks. A refused read
returns a negative errno and leaves the queue and destination unchanged. -/
theorem pipeReport_native_issue {h s w} (inv : Invariant installed h s w)
    (src : SourceFacts h s) {ctx last : Context} (start : ctx.kernel = s.external)
    (ready : Receive.BssSpaceReady ctx.kernel) {t : Task} (found : s.external.task? pid1 = some t)
    (args : Read.Arguments) {f id out} (lookup : descriptorFile? s pid1 args.descriptor.toNat = some f)
    (target : f.target = .pipe id) (nonzero : args.count ≠ 0)
    (span : HandlerWalks.ReadSpan args.buffer.toNat args.count.toNat)
    (ran : (Read.execute args).run ctx = .ok (out,last)) :
    PipeReadEffect ctx.kernel last.kernel id args.buffer.toNat args.count.toNat (readResult out) ∧
      ReadStallFrame ctx.kernel last.kernel (readResult out) := by
  unfold Read.execute at ran
  have tail := Transfers.run_get_bind ran
  dsimp only at tail
  obtain ⟨table,c1,tableRun,tail⟩ := Attempt.run_bind_ok tail
  obtain ⟨rfl,tableAt⟩ := Transfers.run_getFileTable tableRun
  obtain ⟨space,c2,spaceRun,tail⟩ := Attempt.run_bind_ok tail
  obtain ⟨choice,c3,fdRun,tail⟩ := Attempt.run_bind_ok tail
  have kernel := (Walk.Reads.descriptor _ _ _ fdRun).trans (Walk.Reads.space spaceRun)
  cases choice with
  | none =>
    cases tail
    rw [kernel]
    exact ⟨PipeReadEffect.of_error (by decide : Errno.EBADF.result.toInt < 0), ReadStallFrame.refl _ _⟩
  | some d =>
    have fd := Transfers.run_descriptorContext fdRun
    have which : d.openFile.target = .pipe id := by
      exact descriptor_target (start ▸ ready.cur) found lookup target (start ▸ tableAt)
        (fd ▸ d.descriptorPresent) (start ▸ d.openFilePresent)
    have live := src.extra.stop.files d.entry.openFileId d.openFile (start ▸ d.openFilePresent)
    rw [which] at live
    obtain ⟨q,atPipe⟩ := Option.isSome_iff_exists.mp live
    dsimp only at tail
    obtain ⟨check,mid,checked,tail⟩ := Attempt.run_bind_ok tail
    have same := (Transfers.checkedRead _ _ _ _ checked).trans kernel
    cases check with
    | error err =>
      cases tail
      rw [same]
      refine ⟨PipeReadEffect.of_error ?_, ReadStallFrame.refl _ _⟩
      by_cases readable : d.openFile.Readable
      · by_cases fits : AddressSpace.isUserRange args.buffer.toNat args.count.toNat = true
        · have good : (checkRead "read" d args.buffer.toNat args.count.toNat).run c3 =
              .ok (.ok ⟨⟨readable⟩,fits⟩,c3) := by
              simp [checkRead,OpenFile.readable?,readable,transferSupport,which,fits]; rfl
          rw [good] at checked; cases checked
        · have bad : (checkRead "read" d args.buffer.toNat args.count.toNat).run c3 =
              .ok (.error Errno.EFAULT.result,c3) := by
              simp [checkRead,OpenFile.readable?,readable,transferSupport,which,fits]; rfl
          rw [bad] at checked; cases checked; decide
      · have bad : (checkRead "read" d args.buffer.toNat args.count.toNat).run c3 =
            .ok (.error Errno.EBADF.result,c3) := by simp [checkRead,OpenFile.readable?,readable]; rfl
        rw [bad] at checked; cases checked; decide
    | ok access =>
      change (FileOperations.read d space args.buffer args.count access).run mid = .ok (out,last) at tail
      have capped := Nat.min_le_left args.count.toNat maxRwCount
      have small : min args.count.toNat maxRwCount < 2^63 :=
        Nat.lt_of_le_of_lt (Nat.min_le_right ..) (by decide)
      have positive : min args.count.toNat maxRwCount ≠ 0 := by
        have n : args.count.toNat ≠ 0 := by
          intro zero; apply nonzero; exact BitVec.toNat_inj.mp zero
        unfold maxRwCount; omega
      have measured := span.prefix capped
      have foundPipe : mid.kernel.pipe? id = some q := by rw [same,start]; exact atPipe
      rw [← same]
      have mk (body : (Syscalls.Pipe.read d.entry.openFileId d.openFile id args.buffer args.count).run mid =
            .ok (out,last)) : PipeReadEffect mid.kernel last.kernel id args.buffer.toNat args.count.toNat (readResult out) ∧
      ReadStallFrame mid.kernel last.kernel (readResult out) := by
        refine ⟨?_,pipeStall_issue (same ▸ ready.cur) foundPipe _ _ _ _ positive measured.1 body⟩
        cases empty : q.isEmpty with
        | false =>
          exact (nonemptyCopy_issue foundPipe empty _ _ _ _ positive measured.1 body).effect inv
            (same ▸ ready) (congrArg KernelData.spaces (same.trans start)) foundPipe measured.2 capped small
        | true => exact (emptyRead_issue (same ▸ ready.cur) foundPipe empty _ _ _ _ positive body).effect foundPipe
      unfold FileOperations.read at tail
      split at tail <;> first
        | (rename_i alternative; rw [which] at alternative; contradiction)
        | (apply mk; rename_i alt; rw [which] at alt; cases alt; exact tail)
        | contradiction

end ProvableZdr.Gate.Proof.Sub.SealSite.Plain
