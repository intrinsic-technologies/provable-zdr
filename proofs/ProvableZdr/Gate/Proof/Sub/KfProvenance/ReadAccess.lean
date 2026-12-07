import ProvableZdr.Gate.Contracts.Launch.MarkerReadHandler

namespace ProvableZdr.Gate.Proof.Sub.KfProvenance
open LinuxUser LinuxUser.Syscalls

private theorem ok_bind {α β : Type} (x : α) (f : α → Except Stop β) :
    (Except.ok x >>= f) = f x := rfl

/-- A scalar read that returns one through a pipe passed both VFS checks.
The caller retains the exact initial and final handler contexts. -/
theorem read_pipe_access {ctx final : Context} {table id} (a : Files.Read.Arguments)
    (d : Files.DescriptorContext ctx.kernel table) (fd : a.descriptor.toNat = d.descriptor)
    (ftab : ctx.kernel.currentFileTable? = some table) (pipe : d.openFile.target = .pipe id)
    (body : (Files.Read.execute a).run ctx = .ok (.returns 1, final)) :
    ∃ sp, ctx.kernel.currentSpace? = some sp ∧ d.openFile.Readable ∧
      AddressSpace.isUserRange a.buffer.toNat a.count.toNat = true := by
  cases d with
  | mk descriptor entry file slot opened =>
    obtain rfl := fd
    change file.target = .pipe id at pipe
    let d : Files.DescriptorContext ctx.kernel table := ⟨_,entry,file,slot,opened⟩
    have tb : getFileTable.run ctx = .ok (table,ctx) := by
      simp [getFileTable,StateT.run_bind,ftab]; rfl
    cases mp : ctx.kernel.currentSpace? with
    | none =>
      have missing : getAddressSpace.run ctx = .error .currentSpaceMissing := by
        simp [getAddressSpace,StateT.run_bind,mp]; rfl
      simp only [Files.Read.execute,StateT.run_bind,StateT.run_get,pure_bind,tb,ok_bind,missing] at body
      contradiction
    | some sp =>
      have space : getAddressSpace.run ctx = .ok (sp,ctx) := by
        simp [getAddressSpace,StateT.run_bind,mp]; rfl
      have look : (Files.descriptorContext? ctx.kernel table a.descriptor.toNat).run ctx = .ok (some d,ctx) :=
        LinuxUserProofs.VM.descriptorContext_run _ _ _ entry file ctx slot opened
      have base := body
      simp only [Files.Read.execute,StateT.run_bind,StateT.run_get,pure_bind,tb,ok_bind,space] at base
      change (((Files.descriptorContext? ctx.kernel table d.descriptor).run ctx).bind _) = _ at base
      rw [look] at base
      have denied {v : BitVec 64}
          (access : (Files.checkRead "read" d a.buffer.toNat a.count.toNat).run ctx = .ok (.error v,ctx)) :
          v = 1 := by
        change ((Files.checkRead "read" d a.buffer.toNat a.count.toNat).run ctx >>= _) = _ at base
        rw [access] at base
        exact Outcome.returns.inj (congrArg Prod.fst (Except.ok.inj base))
      have readable : file.Readable := by
        apply Classical.byContradiction
        intro bad
        have access : (Files.checkRead "read" d a.buffer.toNat a.count.toNat).run ctx =
            .ok (.error Errno.EBADF.result,ctx) := by simp [Files.checkRead,d,OpenFile.readable?,bad]; rfl
        exact (by decide : Errno.EBADF.result ≠ 1) (denied access)
      have range : AddressSpace.isUserRange a.buffer.toNat a.count.toNat = true := by
        apply Classical.byContradiction
        intro bad
        have access : (Files.checkRead "read" d a.buffer.toNat a.count.toNat).run ctx =
            .ok (.error Errno.EFAULT.result,ctx) := by
          simp [Files.checkRead,d,OpenFile.readable?,readable,Files.transferSupport,pipe,bad]; rfl
        exact (by decide : Errno.EFAULT.result ≠ 1) (denied access)
      exact ⟨sp, rfl, readable, range⟩

end ProvableZdr.Gate.Proof.Sub.KfProvenance
