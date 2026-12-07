import ProvableZdr.Llama2c.Pipe.Read

namespace ProvableZdr.Llama2c.Pipe

open LinuxUser LinuxUserPrelude LinuxUser.Syscalls LinuxUser.Syscalls.Files LinuxUserProofs.VM

/-- Recover the dependent VFS descriptor context from the saved physical descriptor. -/
theorem resolve_fd {s : KernelState} {tid : Tid} {fd : DescriptorNumber} {opened : OpenFile}
    (current : s.external.current = some tid) (file : descriptorFile? s tid fd = some opened) :
    ∃ table, s.external.currentFileTable? = some table ∧
      ∃ d : DescriptorContext s.external table, d.descriptor = fd ∧ d.openFile = opened := by
  cases ht : s.external.task? tid with
  | none => simp [descriptorFile?, ht] at file
  | some task =>
    cases hf : s.external.fileTable? task.fileTable with
    | none => simp [descriptorFile?, ht, hf] at file
    | some table =>
      cases he : table.descriptors.get? fd with
      | none => simp only [descriptorFile?, ht, hf, he, Option.bind_eq_bind, Option.bind_some, Option.bind_none] at file; cases file
      | some entry =>
        simp only [descriptorFile?, ht, hf, he, Option.bind_eq_bind, Option.bind_some] at file
        exact ⟨table, by simp [KernelData.currentFileTable?, KernelData.currentTask?, current, ht, hf],
          ⟨fd,entry,opened,he,file⟩, rfl, rfl⟩

private theorem ok_bind {α β : Type} (x : α) (f : α → Except Stop β) :
    (Except.ok x >>= f) = f x := rfl

private theorem lookup {ctx : Context} {table} (d : DescriptorContext ctx.kernel table) :
    (descriptorContext? ctx.kernel table d.descriptor).run ctx = .ok (some d,ctx) := by
  cases d with
  | mk fd entry opened fdFound fileFound => exact descriptorContext_run _ _ fd entry opened ctx fdFound fileFound

/-- VFS checks the scalar range at the original count before the pipe clamps it. An
out-of-range address therefore gives an ordinary EFAULT, including at count zero. -/
theorem read_pipe (ctx : Context) {table sp} (d : DescriptorContext ctx.kernel table)
    (a : Read.Arguments) (fd : a.descriptor.toNat = d.descriptor)
    (tables : ctx.kernel.currentFileTable? = some table) (space : ctx.kernel.currentSpace? = some sp)
    {id : PipeId} (target : d.openFile.target = .pipe id) (mode : d.openFile.Readable) :
    (Read.execute a).run ctx = if AddressSpace.isUserRange a.buffer.toNat a.count.toNat then
      (Syscalls.Pipe.read d.entry.openFileId d.openFile id a.buffer a.count).run ctx
      else .ok (.returns Errno.EFAULT.result, ctx) := by
  have ft : getFileTable.run ctx = .ok (table,ctx) := by simp [getFileTable, StateT.run_bind, tables]; rfl
  have aspace : getAddressSpace.run ctx = .ok (sp,ctx) := by simp [getAddressSpace, StateT.run_bind, space]; rfl
  simp only [Read.execute, StateT.run_bind, StateT.run_get, pure_bind, ft, ok_bind, aspace, fd, lookup]
  cases r : AddressSpace.isUserRange a.buffer.toNat a.count.toNat with
  | true =>
    have h : (checkRead "read" d a.buffer.toNat a.count.toNat).run ctx = .ok (.ok ⟨⟨mode⟩, r⟩,ctx) := by
      simp [checkRead, OpenFile.readable?, mode, transferSupport, target, r]; rfl
    simp only [h, ok_bind, ite_true]
    unfold FileOperations.read
    split <;> simp_all
  | false =>
    have h : (checkRead "read" d a.buffer.toNat a.count.toNat).run ctx =
        .ok (.error Errno.EFAULT.result,ctx) := by
      simp [checkRead, OpenFile.readable?, mode, transferSupport, target, r]; rfl
    simp only [h, ok_bind, Bool.false_eq_true, ite_false]; rfl

theorem write_pipe (ctx : Context) {table sp} (d : DescriptorContext ctx.kernel table)
    (a : Write.Arguments) (fd : a.descriptor.toNat = d.descriptor)
    (tables : ctx.kernel.currentFileTable? = some table) (space : ctx.kernel.currentSpace? = some sp)
    {id : PipeId} (target : d.openFile.target = .pipe id) (mode : d.openFile.Writable) :
    (Write.execute a).run ctx = if AddressSpace.isUserRange a.buffer.toNat a.count.toNat then
      (Syscalls.Pipe.write d.entry.openFileId d.openFile id a.buffer a.count).run ctx
      else .ok (.returns Errno.EFAULT.result, ctx) := by
  have ft : getFileTable.run ctx = .ok (table,ctx) := by simp [getFileTable, StateT.run_bind, tables]; rfl
  have aspace : getAddressSpace.run ctx = .ok (sp,ctx) := by simp [getAddressSpace, StateT.run_bind, space]; rfl
  simp only [Write.execute, StateT.run_bind, StateT.run_get, pure_bind, ft, ok_bind, aspace, fd, lookup]
  cases r : AddressSpace.isUserRange a.buffer.toNat a.count.toNat with
  | true =>
    have h : (checkWrite "write" d a.buffer.toNat a.count.toNat).run ctx = .ok (.ok ⟨⟨mode⟩, r⟩,ctx) := by
      simp [checkWrite, OpenFile.writable?, mode, transferSupport, target, r]; rfl
    simp only [h, ok_bind, ite_true]
    unfold FileOperations.write
    split <;> simp_all
  | false =>
    have h : (checkWrite "write" d a.buffer.toNat a.count.toNat).run ctx =
        .ok (.error Errno.EFAULT.result,ctx) := by
      simp [checkWrite, OpenFile.writable?, mode, transferSupport, target, r]; rfl
    simp only [h, ok_bind, Bool.false_eq_true, ite_false]; rfl

end ProvableZdr.Llama2c.Pipe
