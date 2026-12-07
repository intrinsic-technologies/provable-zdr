import ProvableZdr.Gate.Contracts.Launch.MarkerReadSource
import LinuxUserProofs.VM.DescriptorAccess

namespace ProvableZdr.Gate.Proof
open LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files LinuxUserProofs

private theorem ok_bind {α β : Type} (x : α) (f : α → Except Stop β) :
    (Except.ok x >>= f) = f x := rfl

/-- Resolve a scalar status read through the descriptor lookup and VFS access
checks. The pipe handler sees the original answer list and user buffer. -/
theorem status_read_handler (ctx : Context) {table space} (d : DescriptorContext ctx.kernel table)
    (args : Read.Arguments) (fd : args.descriptor.toNat = d.descriptor)
    (files : ctx.kernel.currentFileTable? = some table)
    (mapped : ctx.kernel.currentSpace? = some space) {id : PipeId}
    (pipe : d.openFile.target = .pipe id) (readable : d.openFile.Readable)
    (range : AddressSpace.isUserRange args.buffer.toNat args.count.toNat = true) :
    (Read.execute args).run ctx =
      (Syscalls.Pipe.read d.entry.openFileId d.openFile id args.buffer args.count).run ctx := by
  have tables : getFileTable.run ctx = .ok (table,ctx) := by
    simp [getFileTable,StateT.run_bind,files]; rfl
  have spaces : getAddressSpace.run ctx = .ok (space,ctx) := by
    simp [getAddressSpace,StateT.run_bind,mapped]; rfl
  have lookup : (descriptorContext? ctx.kernel table d.descriptor).run ctx = .ok (some d,ctx) := by
    cases d with
    | mk num entry opened found file => exact VM.descriptorContext_run _ _ num entry opened ctx found file
  have access : (checkRead "read" d args.buffer.toNat args.count.toNat).run ctx =
      .ok (.ok ⟨⟨readable⟩,range⟩,ctx) := by
    simp [checkRead,OpenFile.readable?,readable,transferSupport,pipe,range]; rfl
  simp only [Read.execute,StateT.run_bind,StateT.run_get,pure_bind,tables,ok_bind,spaces,
    fd,lookup,access,FileOperations.read,pipe]
  split <;> simp_all

end ProvableZdr.Gate.Proof
