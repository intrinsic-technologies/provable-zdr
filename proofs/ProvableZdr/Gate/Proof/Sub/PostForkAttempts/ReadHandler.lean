import ProvableZdr.Gate.Proof.Sub.PostForkAttempts.PipePass
import ProvableZdr.Gate.Proof.Sub.PostForkAttempts.ReadSpan
import ProvableZdr.Gate.Proof.Sub.HandlerWalks.ReadReplyStorage

namespace ProvableZdr.Gate.Proof.Sub.PostForkAttempts
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls LinuxUser.Syscalls.Files
open Contracts HandlerWalks

structure CopyParent (k : KernelData) : Prop where
  task : ∃ t, k.currentTask? = some t ∧ t.space = (⟨0⟩ : AddressSpaceId)
  private_ : Control.PrivateWrites k
  pages : ∀ sp, k.space? ⟨0⟩ = some sp → Control.BackingPages sp k.backing.nextPage

theorem CopyParent.of_selected {h s w} (inv : Invariant installed h s w) (sel : s.external.current = some pid1) :
    CopyParent s.external := by
  obtain ⟨t,atT,_⟩ := inv.endpoint.pid1Process.task
  exact ⟨⟨t,by simp [KernelData.currentTask?,sel,atT],inv.endpoint.refined.machine.images.taskSpace t atT⟩,
    inv.endpoint.refined.machine.privateWrites,inv.endpoint.refined.machine.backingPages⟩

set_option quotPrecheck false
local notation "PipeOf" => privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.pipeOf

private theorem ok_bind {α β : Type} (x : α) (f : α → Except Stop β) :
    (Except.ok x >>= f) = f x := rfl

private theorem issuedRead {ctx last : Context} {file opened id} {addr count v : BitVec 64}
    (positive : count ≠ 0) (nonneg : 0 ≤ v.toInt) (span : ReadSpan addr.toNat count.toNat)
    (ready : CopyParent ctx.kernel)
    (run : (Pipe.read file opened id addr count).run ctx = .ok (.returns v,last)) :
    PipeResult ctx.kernel last.kernel id addr.toNat v := by
  let len := min count.toNat maxRwCount
  have nz : count.toNat ≠ 0 := fun h => positive (BitVec.eq_of_toNat_eq (by rw [h]; rfl))
  have nonzero : len ≠ 0 := by change min count.toNat 0x7ffff000 ≠ 0; omega
  change (if len == 0 then pure (Syscalls.Outcome.returns 0) else (PipeOf id >>= _)).run ctx = _ at run
  simp only [beq_iff_eq,nonzero,ite_false,StateT.run_bind] at run
  cases found : ctx.kernel.pipe? id with
  | none =>
    rw [(privconst% ProvableZdr.Gate.Contracts.Launch.StatusHandler ProvableZdr.Gate.Proof.MarkerHistory.pipe_absent) ctx found] at run
    contradiction
  | some p =>
    rw [Extra.KernelStop.pipe_lookup_run found,ok_bind] at run
    simp only [StateT.run_get,pure_bind] at run
    split at run
    · cases run; exact (by decide : ¬ 0 ≤ Errno.EAGAIN.result.toInt) nonneg |>.elim
    · obtain ⟨t,current,space⟩ := ready.task
      have small : len < 2^63 := Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (by decide)
      exact pipePass found small (span.prefix (Nat.min_le_left _ _)).1 nonneg current space ready.private_ ready.pages run

/-- For an issued read of a pipe with nonnegative result, Linux checked read access and
ran the scalar pipe handler. This covers error checks before the handler as well. -/
theorem readHandler {ctx last : Context} {raw : RawArguments} {file : OpenFile} {id : PipeId}
    {v : BitVec 64} (ready : CopyParent ctx.kernel)
    (fd : ∃ tbl entry, ctx.kernel.currentFileTable? = some tbl ∧
      tbl.descriptors.get? (raw.arg1.setWidth 32).toNat = some entry ∧
      ctx.kernel.openFiles.openFiles.get? entry.openFileId = some file)
    (target : file.target = .pipe id) (positive : raw.arg3 ≠ 0) (nonneg : 0 ≤ v.toInt)
    (span : ReadSpan raw.arg2.toNat raw.arg3.toNat)
    (run : (Read.execute (.decode raw)).run ctx = .ok (.returns v,last)) :
    file.Readable ∧ PipeResult ctx.kernel last.kernel id raw.arg2.toNat v := by
  obtain ⟨table,entry,atTable,slot,opened⟩ := fd
  let a := Read.Arguments.decode raw
  let d : DescriptorContext ctx.kernel table := ⟨_,entry,file,slot,opened⟩
  have tb : getFileTable.run ctx = .ok (table,ctx) := by
    simp [getFileTable,StateT.run_bind,atTable]; rfl
  cases mp : ctx.kernel.currentSpace? with
  | none =>
    have absent : getAddressSpace.run ctx = .error .currentSpaceMissing := by
      simp [getAddressSpace,StateT.run_bind,mp]; rfl
    simp only [Read.execute,StateT.run_bind,StateT.run_get,pure_bind,tb,ok_bind,absent] at run
    contradiction
  | some sp =>
    have space : getAddressSpace.run ctx = .ok (sp,ctx) := by
      simp [getAddressSpace,StateT.run_bind,mp]; rfl
    have lookup : (descriptorContext? ctx.kernel table d.descriptor).run ctx = .ok (some d,ctx) :=
      VM.descriptorContext_run _ _ _ entry file ctx slot opened
    have denied {err : BitVec 64} (bad : err.toInt < 0)
        (access : (checkRead "read" d a.buffer.toNat a.count.toNat).run ctx = .ok (.error err,ctx)) : False := by
      change (Read.execute a).run ctx = _ at run
      simp only [Read.execute,StateT.run_bind,StateT.run_get,pure_bind,tb,ok_bind,space] at run
      change (((descriptorContext? ctx.kernel table d.descriptor).run ctx).bind _) = _ at run
      rw [lookup] at run
      change ((checkRead "read" d a.buffer.toNat a.count.toNat).run ctx >>= _) = _ at run
      rw [access] at run
      have eq : err = v := Outcome.returns.inj (congrArg Prod.fst (Except.ok.inj run))
      exact (Int.not_lt.mpr nonneg) (eq ▸ bad)
    by_cases readable : file.Readable
    · by_cases range : AddressSpace.isUserRange a.buffer.toNat a.count.toNat = true
      · change (Read.execute a).run ctx = _ at run
        rw [status_read_handler ctx d a rfl atTable mp target readable range] at run
        exact ⟨readable,issuedRead positive nonneg span ready run⟩
      · apply False.elim (denied (err := Errno.EFAULT.result) (by decide) ?_)
        simp [checkRead,d,OpenFile.readable?,readable,transferSupport,target,range]; rfl
    · apply False.elim (denied (err := Errno.EBADF.result) (by decide) ?_)
      simp [checkRead,d,OpenFile.readable?,readable]; rfl

end ProvableZdr.Gate.Proof.Sub.PostForkAttempts
