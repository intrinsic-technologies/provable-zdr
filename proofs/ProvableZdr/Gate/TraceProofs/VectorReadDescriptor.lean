import LinuxUserProofs.VM.Iovec
import LinuxUserProofs.VM.ReadFile

/-! The readv front end reaches a readable file before inspecting its iovec array. -/
namespace LinuxUserProofs.EngineProjection

open LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files LinuxUserProofs.VM

/-- State observed before the first user-memory access for a regular-file readv. -/
structure VectorReadDescriptor (k : KernelData) (raw : RawArguments) where
  table : FileTable
  space : AddressSpace
  desc : DescriptorContext k table
  file : FileId
  selectedTable : k.currentFileTable? = some table
  selectedSpace : k.currentSpace? = some space
  number : desc.descriptor = (raw.arg1.setWidth 32).toNat
  target : desc.openFile.target = .file file
  read : OpenFile.Readable desc.openFile

theorem VectorReadDescriptor.route {k raw} (site : VectorReadDescriptor k raw) {answers growths cpu} :
    (Readv.execute (Readv.Arguments.decode raw)).run ⟨k,answers,[],growths,cpu⟩ =
      (Outcome.returns <$> Readv.executeFile site.desc site.space raw.arg2 (raw.arg3.setWidth 32)).run
        ⟨k,answers,[],growths,cpu⟩ := by
  have descriptor := descriptorContext_run k site.table site.desc.descriptor site.desc.entry site.desc.openFile
    (⟨k,answers,[],growths,cpu⟩ : Context) site.desc.descriptorPresent site.desc.openFilePresent
  have readable : site.desc.openFile.readable? = some ⟨site.read⟩ := by simp [OpenFile.readable?,site.read]
  have check : (checkReadVector "readv" site.desc).run ⟨k,answers,[],growths,cpu⟩ =
      .ok (.ok ⟨site.read⟩,⟨k,answers,[],growths,cpu⟩) := by
    simp only [checkReadVector,readable,transferSupport,site.target,OpenTarget.properties,pure_bind]
    rfl
  have file : FileOperations.readv site.desc site.space raw.arg2 (raw.arg3.setWidth 32) =
      (Outcome.returns <$> Readv.executeFile site.desc site.space raw.arg2 (raw.arg3.setWidth 32)) := by
    simp only [FileOperations.readv,site.target]
  simp only [Readv.execute,Readv.Arguments.decode,getFileTable,getAddressSpace,StateT.run_bind,StateT.run_get,
    pure_bind,site.selectedTable,site.selectedSpace,StateT.run_pure,← site.number,descriptor]
  change (checkReadVector "readv" site.desc).run _ >>= _ = _
  rw [check]
  exact congrArg (fun body : SysM Outcome => body.run ⟨k,answers,[],growths,cpu⟩) file

theorem VectorReadDescriptor.refuse {k raw} (site : VectorReadDescriptor k raw) {answers growths cpu stop}
    (denied : (importUserIovecs raw.arg2 (raw.arg3.setWidth 32).toNat).run ⟨k,answers,[],growths,cpu⟩ = .error stop) :
    (Readv.execute (Readv.Arguments.decode raw)).run ⟨k,answers,[],growths,cpu⟩ = .error stop := by
  rw [site.route,StateT.run_map]
  simp only [Readv.executeFile,StateT.run_bind,denied]
  rfl

/-- An immediate return from importing the array. The imported case proceeds to VFS. -/
def iovecReturn : IovecImport → Option (BitVec 64)
  | .failed error => some error.result
  | .empty => some 0
  | .imported _ => none

end LinuxUserProofs.EngineProjection
