import ProvableZdr.Gate.Proof.Invariant.NoArmedTimer

namespace ProvableZdr.Gate.Proof.Timerfd
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls

theorem NoTimerfd.insert {k : KernelData} (old : NoTimerfd k) (id : OpenFileId) (f : OpenFile)
    (target : ∀ t, f.target ≠ .timerfd t) :
    NoTimerfd {k with openFiles := k.openFiles.insert id f} := by
  intro fd opened timer found
  change (k.openFiles.openFiles.insert id f)[fd]? = some opened at found
  rw [Std.TreeMap.getElem?_insert] at found
  split at found
  · cases found; exact target timer
  · exact old _ _ _ found

theorem NoTimerfd.map_epolls {k : KernelData} (old : NoTimerfd k) (change : Epoll.State → Epoll.State) :
    NoTimerfd {k with openFiles := k.openFiles.mapEpolls change} := by
  intro id file timer found
  simp only [OpenFileTable.mapEpolls,Std.TreeMap.get?_eq_getElem?,Std.TreeMap.getElem?_map] at found
  cases prior : k.openFiles.openFiles[id]? with
  | none => simp [prior] at found
  | some f =>
    rw [prior] at found
    cases f with
    | mk target flags offset =>
      cases target <;> cases found <;> first | exact old id _ timer prior | (intro impossible; contradiction)

theorem NoTimerfd.erase {k : KernelData} (old : NoTimerfd k) (fd : OpenFileId) :
    NoTimerfd {k with openFiles := k.openFiles.erase fd} := by
  let u : KernelData := {k with openFiles.openFiles := k.openFiles.openFiles.erase fd}
  apply NoTimerfd.map_epolls (k := u)
  intro id file timer found
  change (k.openFiles.openFiles.erase fd)[id]? = some file at found
  rw [Std.TreeMap.getElem?_erase] at found
  split at found <;> first | contradiction | exact old id file timer found

private theorem consume {k : KernelData} (old : NoTimerfd k) (id : OpenFileId) :
    NoTimerfd (k.consumeEventfdCounter id).2 := by
  unfold KernelData.consumeEventfdCounter
  split
  · split
    · apply old.insert; intro t bad; contradiction
    · exact old
    · exact old
  · exact old

private theorem irq {k : KernelData} (old : NoTimerfd k) (vm : KvmVmId) :
    NoTimerfd (k.releaseKvmVmIrqfds vm) := by
  unfold KernelData.releaseKvmVmIrqfds
  split
  · exact old
  · apply List.foldlRecOn (motive := NoTimerfd) _ _ old
    intro u prior reg _
    dsimp only
    have kept := consume prior reg.openFileId
    split
    · exact kept.map_epolls _
    · exact kept

private theorem sweep {k : KernelData} (old : NoTimerfd k) (space : AddressSpaceId) («slots» : KvmVmId → Bool) :
    NoTimerfd (k.releaseKvm space «slots») := by
  have files : NoTimerfd k.releaseKvmFiles := by
    unfold KernelData.releaseKvmFiles
    apply List.foldlRecOn (motive := NoTimerfd) _ _ old
    rintro u prior ⟨id,f⟩ _
    dsimp only
    split
    · split <;> first | exact prior | exact prior.erase id
    · split <;> first | exact prior | exact (irq prior _).erase id
    all_goals exact prior
  unfold KernelData.releaseKvm
  apply List.foldlRecOn (motive := NoTimerfd) _ _ files
  rintro u prior ⟨id,vm⟩ _
  dsimp only
  split
  · exact prior
  · unfold KernelData.destroyKvmVm
    split <;> first | exact prior | split <;> exact prior

/-- The return-time driver sweep may remove files, consume eventfd counters
and wake epoll waiters. None of these actions installs a timer description. -/
theorem release_no_timerfd {ctx last : Context} {space : AddressSpaceId}
    (old : NoTimerfd ctx.kernel) (ran : (Driver.releaseUnheld space).run ctx = .ok ((),last)) :
    NoTimerfd last.kernel := by
  unfold Driver.releaseUnheld Kvm.releaseUnheld at ran
  simp only [StateT.run_bind,StateT.run_get,pure_bind] at ran
  simp only [bind,Except.bind] at ran
  split at ran
  · contradiction
  · rename_i pair parsed
    cases ran
    exact sweep old space (fun id => !pair.1.contains id)

end ProvableZdr.Gate.Proof.Timerfd
