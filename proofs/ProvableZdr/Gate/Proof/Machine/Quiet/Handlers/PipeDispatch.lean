import ProvableZdr.Gate.Proof.Machine.Quiet.Handlers.PipeWalk
import ProvableZdr.Gate.Proof.Machine.Quiet.HandlerDispatch

/-! # From a handler to the dispatch

The driver sweep after a handler (`withDriverReleaseOnReturn`) keeps the pipes, so a handler
that keeps the pipe bytes keeps them through `Syscalls.execute`. -/

namespace ProvableZdr.Gate.Proof.Quiet.Handlers
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls

private theorem irq_pipes (k : KernelData) (vm : KvmVmId) :
    (k.releaseKvmVmIrqfds vm).pipes = k.pipes := by
  have counter (v : KernelData) (file : OpenFileId) : (v.consumeEventfdCounter file).2.pipes = v.pipes := by
    unfold KernelData.consumeEventfdCounter
    repeat first | rfl | split
  unfold KernelData.releaseKvmVmIrqfds
  split
  · rfl
  · apply List.foldlRecOn (motive := fun (u : KernelData) => u.pipes = k.pipes) _ _ rfl
    rintro u same reg _
    dsimp only
    split <;> exact (counter u reg.openFileId).trans same

private theorem release_pipes (k : KernelData) (space : AddressSpaceId) («slots» : KvmVmId → Bool) :
    (k.releaseKvm space «slots»).pipes = k.pipes := by
  have files : k.releaseKvmFiles.pipes = k.pipes := by
    unfold KernelData.releaseKvmFiles
    apply List.foldlRecOn (motive := fun (u : KernelData) => u.pipes = k.pipes) _ _ rfl
    rintro u same ⟨id, f⟩ _
    dsimp only
    repeat first | exact same | exact (irq_pipes u _).trans same | split
  unfold KernelData.releaseKvm
  apply List.foldlRecOn (motive := fun (u : KernelData) => u.pipes = k.pipes) _ _ files
  rintro u same ⟨id, vm⟩ _
  dsimp only
  split
  · exact same
  · unfold KernelData.destroyKvmVm
    split <;> first | exact same | split <;> exact same

theorem driver_pipes {ctx last : Context} {space : AddressSpaceId}
    (ran : (Driver.releaseUnheld space).run ctx = .ok ((), last)) : last.kernel.pipes = ctx.kernel.pipes := by
  unfold Driver.releaseUnheld Kvm.releaseUnheld at ran
  simp only [StateT.run_bind, StateT.run_get, pure_bind] at ran
  simp only [bind, Except.bind] at ran
  split at ran
  · contradiction
  · rename_i pair parsed
    cases ran
    exact release_pipes ctx.kernel space (fun id => !pair.1.contains id)

/-- The driver sweep after a handler keeps the pipes and the outcome. -/
private theorem release_run {body : SysM Outcome} {ctx last : Context} {o : Outcome}
    (ran : (withDriverReleaseOnReturn body).run ctx = .ok (o, last)) :
    ∃ mid, body.run ctx = .ok (o, mid) ∧ last.kernel.pipes = mid.kernel.pipes := by
  unfold withDriverReleaseOnReturn at ran
  obtain ⟨out, mid, inner, tail⟩ := run_bind_ok ran
  have key : o = out ∧ last.kernel.pipes = mid.kernel.pipes := by
    clear inner ran
    dsimp only at tail
    split at tail
    · obtain ⟨_, c, read, release⟩ := run_bind_ok tail
      obtain ⟨rfl, _⟩ := run_getCurrentTask read
      obtain ⟨⟨⟩, after, sweep, done_⟩ := run_bind_ok release
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj done_)
      exact ⟨rfl, driver_pipes sweep⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj tail)
      exact ⟨rfl, rfl⟩
  obtain ⟨rfl, same⟩ := key
  exact ⟨mid, inner, same⟩

/-- A dispatched handler's run, with the pipes of the dispatch's kernel. -/
theorem dispatch_run {k : KernelData} {nr : BitVec 64} {raw answers cpu r} {handler : Handler}
    (route : catalog.lookup nr = some handler) (ran : Syscalls.execute k nr raw answers cpu = .ok r) :
    ∃ last, (handler raw).run { kernel := k, answers, cpu } = .ok (r.outcome, last) ∧
      r.kernel.pipes = last.kernel.pipes := by
  unfold Syscalls.execute at ran
  rw [route] at ran
  obtain ⟨last, whole, kernel⟩ := Walk.runOutcome_ok ran
  obtain ⟨mid, body, same⟩ := release_run whole
  exact ⟨mid, body, by rw [kernel]; exact same⟩

/-- A handler that keeps the pipe bytes keeps them through the dispatch. -/
theorem execute_pipeKept {k : KernelData} {nr : BitVec 64} {raw answers cpu r} {handler : Handler}
    (route : catalog.lookup nr = some handler) (act : Walk.Act PipeKept (handler raw))
    (ran : Syscalls.execute k nr raw answers cpu = .ok r) : PipeKept k r.kernel := by
  obtain ⟨last, body, same⟩ := dispatch_run route ran
  exact (act body).trans (PipeKept.same same)

end ProvableZdr.Gate.Proof.Quiet.Handlers
