import ProvableZdr.Gate.Contracts.Sink.Close
import LinuxUser.Kvm.Release

namespace ProvableZdr.Gate.Contracts.Sink
open LinuxUser LinuxUser.Syscalls

private theorem fold_preserves {α σ : Type} {P : σ → Prop} (items : List α) (step : σ → α → σ)
    (s : σ) (initial : P s) (each : ∀ x ∈ items, ∀ state, P state → P (step state x)) :
    P (items.foldl step s) := by
  induction items generalizing s with
  | nil => exact initial
  | cons x xs ih =>
    exact ih _ (each x List.mem_cons_self s initial)
      (fun y member => each y (List.mem_cons_of_mem _ member))

private theorem kept_erase {files : OpenFileTable} {file reader : OpenFileId} {rd : OpenFile}
    {sink : PipeId} (other : file ≠ reader) (found : files.openFiles.get? reader = some rd)
    (pipe : rd.target = .pipe sink) : (files.erase file).openFiles.get? reader = some rd := by
  unfold OpenFileTable.erase
  apply pipe_mapEpolls _ _ _ pipe
  simpa [Std.TreeMap.getElem?_erase, other, Ne.symm other] using found

private theorem counter_frame (k : KernelData) (file reader : OpenFileId) {rd : OpenFile}
    {sink : PipeId} (found : k.openFiles.openFiles.get? reader = some rd) (pipe : rd.target = .pipe sink) :
    (k.consumeEventfdCounter file).2.pipes = k.pipes ∧
      (k.consumeEventfdCounter file).2.openFiles.openFiles.get? reader = some rd := by
  unfold KernelData.consumeEventfdCounter
  split
  · rename_i opened located
    split
    · rename_i state eventfd
      have other : file ≠ reader := by
        rintro rfl
        obtain rfl := Option.some.inj (found.symm.trans located)
        simp [pipe, OpenTarget.testEventfd] at eventfd
      exact ⟨rfl, by simpa [OpenFileTable.insert, Std.TreeMap.getElem?_insert, other, Ne.symm other] using found⟩
    all_goals exact ⟨rfl, found⟩
  · exact ⟨rfl, found⟩

private theorem irqfd_frame (k : KernelData) (vm : KvmVmId) {reader : OpenFileId} {rd : OpenFile}
    {sink : PipeId} (found : k.openFiles.openFiles.get? reader = some rd) (pipe : rd.target = .pipe sink) :
    (k.releaseKvmVmIrqfds vm).pipes = k.pipes ∧
      (k.releaseKvmVmIrqfds vm).openFiles.openFiles.get? reader = some rd := by
  unfold KernelData.releaseKvmVmIrqfds
  split
  · exact ⟨rfl, found⟩
  · apply fold_preserves (P := fun u : KernelData => u.pipes = k.pipes ∧
        u.openFiles.openFiles.get? reader = some rd) _ _ k ⟨rfl, found⟩
    intro reg _ current h
    have keep := counter_frame current reg.openFileId reader h.2 pipe
    dsimp only
    split
    · exact ⟨keep.1.trans h.1, pipe_mapEpolls _ _ keep.2 pipe⟩
    · exact ⟨keep.1.trans h.1, keep.2⟩

/-- The return-to-user driver sweep may release unheld VM/vCPU descriptions.
A pipe reader survives even if a VM teardown consumes eventfd counters or
removes epoll interests. -/
theorem release_kvm_frame (k : KernelData) (space : AddressSpaceId) («slots» : KvmVmId → Bool)
    {reader : OpenFileId} {rd : OpenFile} {sink : PipeId}
    (found : k.openFiles.openFiles.get? reader = some rd) (pipe : rd.target = .pipe sink) :
    (k.releaseKvm space «slots»).pipes = k.pipes ∧
      (k.releaseKvm space «slots»).openFiles.openFiles.get? reader = some rd := by
  let preserves (u : KernelData) := u.pipes = k.pipes ∧ u.openFiles.openFiles.get? reader = some rd
  have files : preserves k.releaseKvmFiles := by
    apply fold_preserves (P := preserves) _ _ k ⟨rfl, found⟩
    rintro ⟨id, f⟩ member current h
    have distinct (isKvm : ∃ obj, f.target.testKvmObject = .is obj) : id ≠ reader := by
      rintro rfl
      obtain rfl := Option.some.inj (found.symm.trans (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp member))
      obtain ⟨obj, hobj⟩ := isKvm
      simp [pipe, OpenTarget.testKvmObject] at hobj
    dsimp only
    split <;> try exact h
    · rename_i obj allowed
      split <;> try exact h
      exact ⟨h.1, kept_erase (distinct ⟨_, allowed⟩) h.2 pipe⟩
    · rename_i vm allowed
      split <;> try exact h
      have irq := irqfd_frame current vm h.2 pipe
      exact ⟨irq.1.trans h.1, kept_erase (distinct ⟨_, allowed⟩) irq.2 pipe⟩
  apply fold_preserves (P := preserves) _ _ _ files
  rintro ⟨id, vm⟩ _ current h
  dsimp only
  split <;> try exact h
  unfold KernelData.destroyKvmVm
  split
  · split <;> exact h
  · exact h

/-- Invert the final driver call even when unrelated pending VM teardowns
consume extra answers. The kernel supplied to releaseKvm is the initial one. -/
theorem driver_release_frame (space : AddressSpaceId) {ctx last : Context}
    {reader : OpenFileId} {rd : OpenFile} {sink : PipeId}
    (found : ctx.kernel.openFiles.openFiles.get? reader = some rd) (pipe : rd.target = .pipe sink)
    (accepted : (Kvm.releaseUnheld space).run ctx = .ok ((), last)) :
    last.kernel.pipes = ctx.kernel.pipes ∧ last.kernel.openFiles.openFiles.get? reader = some rd := by
  unfold Kvm.releaseUnheld at accepted
  simp only [StateT.run_bind, StateT.run_get, pure_bind] at accepted
  simp only [bind, Except.bind] at accepted
  split at accepted
  · contradiction
  · cases accepted
    apply release_kvm_frame _ _ _ found pipe

end ProvableZdr.Gate.Contracts.Sink
