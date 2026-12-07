import ProvableZdr.Gate.Proof.EngineProjection.ReadRegularEffect

namespace ProvableZdr.Gate.Proof.EngineProjectionCases.ReadFile
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUserProofs.EngineProjection LinuxUser.Syscalls LinuxUser.Syscalls.Files
open VM Extra.KernelStop

private theorem fileOp {k table id sp} (d : DescriptorContext k table) (buf n : BitVec 64)
    (access : ReadBuffer d buf.toNat n.toNat) (target : d.openFile.target = .file id) :
    FileOperations.read d sp buf n access = Read.executeFile d sp buf n := by
  unfold FileOperations.read
  split <;> rename_i h <;> rw [target] at h <;> try contradiction

private theorem prepare {ctx : Context} {t e tid sp table size pages} (file : FileContext ctx.kernel table)
    (buf n : BitVec 64) (readable : OpenFile.Readable file.openFile)
    (user : AddressSpace.isUserRange buf.toNat n.toNat = true)
    (kind : file.metadata.kind = .regular) (fs : file.metadata.fileSystemType = some .tmpfs)
    (contents : ctx.kernel.fileSystem.contents.get? file.file = some (.known size pages))
    (vm : ctx.kernel.currentSpace? = some sp) (cur : ctx.kernel.current = some tid)
    (row : ctx.kernel.currentTask? = some t) (regions : ReadDestination.FileRegions sp)
    (allocated : MappedPagesAllocated sp ctx.kernel.backing) (active : ctx.failedGrowths ≠ none)
    (no : NoKvm ctx.kernel) :
    match (Read.executeFile file.toDescriptorContext sp buf n).run ctx with
    | .error stop => ReadStop ctx.kernel ctx stop
    | .ok (out,last) => ReadResult tid t e out last.kernel := by
  have rd : file.openFile.readable? = some ⟨readable⟩ := by simp [OpenFile.readable?,readable]
  have notDevice : file.metadata.kind.specialDevice?.isSome = false := by rw [kind]; rfl
  have notDev : reachesDevtmpfsFile file.metadata = false := by unfold reachesDevtmpfsFile; rw [kind,fs]; rfl
  simp only [Read.executeFile,fileContext_selected,gapOnDeviceNodeOrDevtmpfsFile,notDevice,notDev,
    Bool.false_eq_true,↓reduceIte,pure_bind,rd]
  cases range : transferRange? file.openFile.offset n.toNat with
  | none => exact ⟨cur,no,row,rfl⟩
  | some valid =>
    let c : Read.FileTarget.Context ctx.kernel table := ⟨file,sp,buf.toNat,n.toNat,readable,valid.down⟩
    let reg : ReadRegularContext ctx.kernel c.toTransfer := ⟨size,pages,kind,contents,_,rfl⟩
    have selected : readRegularContext? ctx.kernel c.toTransfer = some reg :=
      (privconst% LinuxUserProofs.VM.ReadFile LinuxUserProofs.VM.selected_regular) reg
    have sep := ReadDestination.scalar_separate (ctx := c.toTransfer) regions reg
    dsimp only [c] at selected
    -- lean-x86: a tmpfs file passes the `O_DIRECT` guard (`LinuxLemmas.Read`).
    simp only [LinuxLemmas.gapOnDirectTransfer_pass "read" file (LinuxLemmas.directGuard_of_tmpfs _ fs),pure_bind]
    simp only [kind,reduceBEq,Bool.false_eq_true,↓reduceIte]
    rw [selected]
    simp only [Option.any_some,sep,Bool.false_eq_true,↓reduceIte]
    have cls := regularTail (e := e) c reg buf rfl cur row vm regions allocated user no ctx rfl active
    cases ran : ((do
      reg.checkDestination
      let choice ← readTransferChoice "read" .current ctx.kernel c.toTransfer (some reg)
      Outcome.returns <$> Read.effect ctx.kernel (.file c) choice) : SysM Outcome).run ctx with
    | error err => simpa only [ran] using cls
    | ok pair =>
      obtain ⟨out,last⟩ := pair
      simpa only [ran] using cls

/-- Resolve an occupied regular descriptor and classify read's permission, range,
choice, stack-growth and copy outcomes for this attempt. -/
theorem scalar {ctx : Context} {t e tid raw sp table size pages} (file : FileContext ctx.kernel table)
    (fd : (raw.arg1.setWidth 32).toNat = file.descriptor) (files : ctx.kernel.currentFileTable? = some table)
    (kind : file.metadata.kind = .regular) (fs : file.metadata.fileSystemType = some .tmpfs)
    (contents : ctx.kernel.fileSystem.contents.get? file.file = some (.known size pages))
    (vm : ctx.kernel.currentSpace? = some sp) (cur : ctx.kernel.current = some tid)
    (row : ctx.kernel.currentTask? = some t) (regions : ReadDestination.FileRegions sp)
    (allocated : MappedPagesAllocated sp ctx.kernel.backing) (active : ctx.failedGrowths ≠ none)
    (no : NoKvm ctx.kernel) :
    match (Read.execute (Read.Arguments.decode raw)).run ctx with
    | .error why => ReadStop ctx.kernel ctx why
    | .ok (out,last) => ReadResult tid t e out last.kernel := by
  have desc := descriptorContext_run ctx.kernel table file.descriptor file.entry file.openFile ctx
    file.descriptorPresent file.openFilePresent
  simp only [Read.execute,Read.Arguments.decode,getFileTable,getAddressSpace,StateT.run_bind,
    StateT.run_get,pure_bind,files,vm,StateT.run_pure,fd,desc]
  cases rd : file.openFile.readable? with
  | none =>
    simp only [checkRead,rd,pure_bind,StateT.run_pure]
    exact ⟨cur,no,row,rfl⟩
  | some witness =>
    simp only [checkRead,rd,transferSupport,file.targetIsFile,OpenTarget.properties,pure_bind]
    by_cases user : AddressSpace.isUserRange raw.arg2.toNat raw.arg3.toNat = true
    · simp only [dite_eq_left user,StateT.run_pure,pure_bind,fileOp _ _ _ _ file.targetIsFile]
      exact prepare file _ _ witness.down user kind fs contents vm cur row regions allocated active no
    · simp only [dite_eq_right user,StateT.run_pure,pure_bind]
      exact ⟨cur,no,row,rfl⟩

end ProvableZdr.Gate.Proof.EngineProjectionCases.ReadFile
