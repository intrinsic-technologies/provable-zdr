import ProvableZdr.Gate.Proof.EngineProjection.ReadvAttempt

namespace ProvableZdr.Gate.Proof.EngineProjectionCases.ReadFile
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUserProofs.EngineProjection
open LinuxUser.Syscalls LinuxUser.Syscalls.Files VM Extra.KernelStop

private theorem prepareVec {k : KernelData} {t e tid sp table size pages} (file : FileContext k table)
    (addr : BitVec 64) (count : BitVec 32) (readable : OpenFile.Readable file.openFile)
    (kind : file.metadata.kind = .regular) (fs : file.metadata.fileSystemType = some .tmpfs)
    (contents : k.fileSystem.contents.get? file.file = some (.known size pages))
    (vm : k.currentSpace? = some sp) (cur : k.current = some tid) (row : k.currentTask? = some t)
    (regions : ReadDestination.FileRegions sp) (allocated : MappedPagesAllocated sp k.backing)
    (no : NoKvm k) (small : count.toNat ≤ fastIovCount) (copies : VectorImport.ArrayCopies k t addr count.toNat) :
    Attempt k (ReadResult tid t e) (Outcome.returns <$> Readv.executeFile file.toDescriptorContext sp addr count) := by
  have rd : file.openFile.readable? = some ⟨readable⟩ := by simp [OpenFile.readable?,readable]
  have notDevice : file.metadata.kind.specialDevice?.isSome = false := by rw [kind]; rfl
  have notDev : reachesDevtmpfsFile file.metadata = false := by unfold reachesDevtmpfsFile; rw [kind,fs]; rfl
  unfold Readv.executeFile
  rw [map_bind]
  apply VectorImport.afterImport (VectorImport.step row vm _ _ small copies)
  intro x good
  cases x with
  | failed err => exact VectorImport.ordinary cur row no _ good
  | empty => exact VectorImport.ordinary cur row no _ rfl
  | imported it =>
    simp only [pure_bind,fileContext_selected,gapOnDeviceNodeOrDevtmpfsFile,notDevice,notDev,
      Bool.false_eq_true,↓reduceIte,rd]
    cases range : transferRange? file.openFile.offset it.request with
    | none => exact VectorImport.ordinary cur row no _ rfl
    | some valid =>
      let c : Readv.Context k table := {file with space := sp,iovecs := it,readable,rangeValid := valid.down}
      let reg : ReadIovecRegularContext k c.toTransfer := ⟨size,pages,kind,contents,_,rfl⟩
      have selected := (privconst% ProvableZdr.Gate.TraceProofs.RegularReadvDispatch LinuxUserProofs.EngineProjection.selected_regular) reg
      have sep := ReadDestination.vector_separate (ctx := c.toTransfer) regions reg
      dsimp only [c] at selected
      -- lean-x86: a tmpfs file passes the `O_DIRECT` guard (`LinuxLemmas.Read`).
      simp only [LinuxLemmas.gapOnDirectTransfer_pass "readv" file (LinuxLemmas.directGuard_of_tmpfs _ fs),pure_bind]
      simp only [kind,reduceBEq,Bool.false_eq_true,↓reduceIte]
      rw [selected]
      simp only [Option.any_some,sep,Bool.false_eq_true,↓reduceIte,map_bind]
      exact readvTransfer c reg good.2 cur row
        (by simpa only [KernelData.currentSpace?,row,Option.bind_some] using vm) regions allocated no

/-- Resolve the regular descriptor before importing the user vector. -/
theorem vector {ctx : Context} {t e tid raw sp table size pages} (file : FileContext ctx.kernel table)
    (fd : (raw.arg1.setWidth 32).toNat = file.descriptor) (files : ctx.kernel.currentFileTable? = some table)
    (kind : file.metadata.kind = .regular) (fs : file.metadata.fileSystemType = some .tmpfs)
    (contents : ctx.kernel.fileSystem.contents.get? file.file = some (.known size pages))
    (vm : ctx.kernel.currentSpace? = some sp) (cur : ctx.kernel.current = some tid)
    (row : ctx.kernel.currentTask? = some t) (regions : ReadDestination.FileRegions sp)
    (allocated : MappedPagesAllocated sp ctx.kernel.backing) (active : ctx.failedGrowths ≠ none)
    (no : NoKvm ctx.kernel) (small : (raw.arg3.setWidth 32).toNat ≤ fastIovCount)
    (copies : VectorImport.ArrayCopies ctx.kernel t raw.arg2 (raw.arg3.setWidth 32).toNat) :
    match (Readv.execute (Readv.Arguments.decode raw)).run ctx with
    | .error why => ReadStop ctx.kernel ctx why
    | .ok (out,last) => ReadResult tid t e out last.kernel := by
  have desc := descriptorContext_run ctx.kernel table file.descriptor file.entry file.openFile ctx
    file.descriptorPresent file.openFilePresent
  simp only [Readv.execute,Readv.Arguments.decode,getFileTable,getAddressSpace,StateT.run_bind,
    StateT.run_get,pure_bind,files,vm,StateT.run_pure,fd,desc]
  cases rd : file.openFile.readable? with
  | none =>
    simp only [checkReadVector,rd,pure_bind,StateT.run_pure]
    exact ⟨cur,no,row,rfl⟩
  | some witness =>
    simp only [checkReadVector,rd,transferSupport,file.targetIsFile,OpenTarget.properties,pure_bind,
      StateT.run_pure,FileOperations.readv]
    have done := prepareVec (e := e) file _ _ witness.down kind fs contents vm cur row regions allocated no small copies ctx rfl active
    generalize ran : (Outcome.returns <$> Readv.executeFile file.toDescriptorContext sp raw.arg2 (raw.arg3.setWidth 32)).run ctx = result at *
    cases result <;> exact done

end ProvableZdr.Gate.Proof.EngineProjectionCases.ReadFile
