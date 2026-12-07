import ProvableZdr.Gate.Proof.EngineProjection.VectorErrors
import ProvableZdr.Gate.Proof.EngineProjection.CopyBounds
import ProvableZdr.Gate.TraceProofs.RegularReadvDispatch

namespace ProvableZdr.Gate.Proof.EngineProjectionCases
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUserProofs.EngineProjection
open LinuxUser.Syscalls LinuxUser.Syscalls.Files VM Extra.KernelStop

theorem VectorImport.afterImport {k : KernelData} {v n} {post : Outcome → KernelData → Prop}
    {f : IovecImport → SysM Outcome} (first : ReadStep k (importUserIovecs v n))
    (next : ∀ x, VectorImport.ResultOk x → ReadFile.Attempt k post (f x)) :
    ReadFile.Attempt k post (importUserIovecs v n >>= f) := by
  intro c kernel scope
  have h := first c kernel scope
  rw [StateT.run_bind]
  cases step : (importUserIovecs v n).run c with
  | error why => simpa only [step,Bind.bind,Except.bind] using h
  | ok pair =>
    obtain ⟨x,mid⟩ := pair
    rw [step] at h
    have tail := next x (result step) mid h.kernel h.activeGrowth
    simp only [Bind.bind,Except.bind]
    cases ran : (f x).run mid with
    | error err =>
      rw [ran] at tail
      refine ⟨tail.toCopyStop,?_⟩
      intro id start n rem eq
      exact List.length_pos_iff.mp (Nat.lt_of_lt_of_le (List.length_pos_iff.mpr (tail.packet _ _ _ _ eq)) h.length)
    | ok pair =>
      obtain ⟨out,endCtx⟩ := pair
      rw [ran] at tail
      exact tail

theorem VectorImport.ordinary {k tid t e} (cur : k.current = some tid) (row : k.currentTask? = some t)
    (no : NoKvm k) (v : BitVec 64) (normal : Errno.restartCode? v = none) :
    ReadFile.Attempt k (ReadResult tid t e) (pure (.returns v)) := by
  intro c kernel _
  change ReadResult tid t e (.returns v) c.kernel
  rw [kernel]
  exact ⟨cur,no,row,normal⟩

theorem readvPipe {ctx : Context} {t e tid raw sp table id pipe}
    (d : DescriptorContext ctx.kernel table) (fd : (raw.arg1.setWidth 32).toNat = d.descriptor)
    (files : ctx.kernel.currentFileTable? = some table) (vm : ctx.kernel.currentSpace? = some sp)
    (cur : ctx.kernel.current = some tid) (row : ctx.kernel.currentTask? = some t)
    (phase : t.phase = .syscall e) (target : d.openFile.target = .pipe id)
    (live : ctx.kernel.pipe? id = some pipe) (blocking : d.openFile.hasFlag OpenFlags.O_NONBLOCK = false)
    (regions : ReadDestination.FileRegions sp) (scope : ctx.failedGrowths ≠ none) (no : VM.NoKvm ctx.kernel)
    (small : (raw.arg3.setWidth 32).toNat ≤ fastIovCount)
    (copies : VectorImport.ArrayCopies ctx.kernel t raw.arg2 (raw.arg3.setWidth 32).toNat) :
    match (Readv.execute (Readv.Arguments.decode raw)).run ctx with
    | .error why => ReadStop ctx.kernel ctx why
    | .ok (out,last) => ReadResult tid t e out last.kernel := by
  have desc := descriptorContext_run ctx.kernel table d.descriptor d.entry d.openFile ctx
    d.descriptorPresent d.openFilePresent
  simp only [Readv.execute,Readv.Arguments.decode,getFileTable,getAddressSpace,StateT.run_bind,
    StateT.run_get,pure_bind,files,vm,StateT.run_pure,fd,desc]
  cases rd : d.openFile.readable? with
  | none =>
    simp only [checkReadVector,rd,pure_bind,StateT.run_pure]
    exact ⟨cur,no,row,rfl⟩
  | some witness =>
    simp only [checkReadVector,rd,transferSupport,target,OpenTarget.properties,pure_bind,
      StateT.run_pure,FileOperations.readv,Pipe.vector,Bool.false_eq_true,ite_false]
    let f : IovecImport → SysM Outcome := fun
      | .failed err => pure (.returns err.result)
      | .empty => pure (.returns 0)
      | .imported it => (privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.readIterator)
          d.entry.openFileId d.openFile id it.buffers it.request
    suffices h : ReadFile.Attempt ctx.kernel (ReadResult tid t e) (importUserIovecs raw.arg2 (raw.arg3.setWidth 32).toNat >>= f) by
      have done := h ctx rfl scope
      cases result : (importUserIovecs raw.arg2 (raw.arg3.setWidth 32).toNat >>= f).run ctx with
      | error err => rw [result] at done; exact done
      | ok pair =>
        obtain ⟨out,last⟩ := pair
        rw [result] at done
        exact done
    apply VectorImport.afterImport (VectorImport.step row vm _ _ small copies)
    intro x good
    cases x with
    | failed err => exact VectorImport.ordinary cur row no _ good
    | empty => exact VectorImport.ordinary cur row no _ rfl
    | imported iter =>
      intro c same active
      have done := ReadPipe.packet (file := d.entry.openFileId) regions active (same ▸ vm) (same ▸ cur) (same ▸ row) phase
        (same ▸ live) blocking (same ▸ no) iter.buffers iter.request good.1
      cases ran : (f (.imported iter)).run c with
      | error err =>
        change ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.readIterator) d.entry.openFileId d.openFile id iter.buffers iter.request).run c = _ at ran
        rw [ran] at done
        exact same ▸ done
      | ok pair =>
        obtain ⟨out,last⟩ := pair
        change ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.readIterator) d.entry.openFileId d.openFile id iter.buffers iter.request).run c = _ at ran
        rw [ran] at done
        exact done

end ProvableZdr.Gate.Proof.EngineProjectionCases
