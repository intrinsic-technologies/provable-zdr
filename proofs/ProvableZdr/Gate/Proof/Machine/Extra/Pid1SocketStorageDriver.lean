import ProvableZdr.Gate.Proof.Machine.Extra.Pid1SocketBootStorage

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.Pid1SocketFiles.BootStorage
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls

variable {shape : BootStorage.DescriptorStorage}
local notation "Tracked" => BootStorage.DescriptorStorage.Holds shape

private theorem counter {k : KernelData} (h : Tracked k) (fd : OpenFileId) :
    Tracked (k.consumeEventfdCounter fd).2 := by
  unfold KernelData.consumeEventfdCounter
  repeat first | exact h | split

theorem irq {k : KernelData} (h : Tracked k) (vm : KvmVmId) :
    Tracked (k.releaseKvmVmIrqfds vm) := by
  unfold KernelData.releaseKvmVmIrqfds
  split
  · exact h
  · apply List.foldlRecOn (motive := Tracked) _ _ h
    intro v old reg _
    dsimp only
    split <;> exact counter old _

/-- The sweep can erase open descriptions, notify epolls and unmap VM pages.
It neither installs a descriptor table nor queues ancillary rights. -/
theorem driver {ctx last : Context} {space} (prior : Tracked ctx.kernel)
    (ran : (Driver.releaseUnheld space).run ctx = .ok ((),last)) : Tracked last.kernel := by
  unfold Driver.releaseUnheld Kvm.releaseUnheld at ran
  simp only [StateT.run_bind,StateT.run_get,pure_bind] at ran
  simp only [bind,Except.bind] at ran
  split at ran <;> try contradiction
  cases ran
  have files : Tracked ctx.kernel.releaseKvmFiles := by
    unfold KernelData.releaseKvmFiles
    apply List.foldlRecOn (motive := Tracked) _ _ prior
    rintro k old ⟨fd,f⟩ _
    dsimp only
    repeat first | exact old | exact irq old _ | split
  change Tracked (KernelData.releaseKvm ctx.kernel space _)
  unfold KernelData.releaseKvm
  apply List.foldlRecOn (motive := Tracked) _ _ files
  rintro k old ⟨id,vm⟩ _
  dsimp only
  split
  · exact old
  · unfold KernelData.destroyKvmVm
    repeat first | exact old | exact DescriptorStorage.memory old (.modifySpace ..) | split

theorem dispatch {k : KernelData} {nr raw a cpu r handler}
    (entry : catalog.lookup nr = some handler)
    (body : ∀ {last out}, (handler raw).run {kernel := k,answers := a,cpu := cpu} = .ok (out,last) →
      Tracked last.kernel) (ran : Syscalls.execute k nr raw a cpu = .ok r) : Tracked r.kernel := by
  unfold Syscalls.execute at ran
  rw [entry] at ran
  obtain ⟨last,wrapped,done_⟩ := Walk.runOutcome_ok ran
  rw [done_]
  unfold withDriverReleaseOnReturn at wrapped
  obtain ⟨out,mid,act,tail⟩ := run_bind_ok wrapped
  have h := body act
  dsimp only at tail
  split at tail
  · obtain ⟨task,c1,got,next⟩ := run_bind_ok tail
    rw [(run_getCurrentTask got).1] at next
    obtain ⟨answer,c2,sweep,end_⟩ := run_bind_ok next
    cases answer
    exact (Prod.mk.inj (Except.ok.inj end_)).2 ▸ driver h sweep
  · exact (Prod.mk.inj (Except.ok.inj tail)).2 ▸ h

theorem returning {k : KernelData} {nr raw a cpu r} {f : RawArguments → SysM (BitVec 64)}
    (prior : Tracked k) (entry : catalog.lookup nr = some (Handler.returning f))
    (body : Files.WriteActions.KernelKeeps Tracked (f raw)) (ran : Syscalls.execute k nr raw a cpu = .ok r) :
    Tracked r.kernel := by
  apply dispatch entry _ ran
  intro last out wrapped
  obtain ⟨_,inner,_⟩ := Walk.returning_run wrapped
  exact body prior inner

theorem growing {α : Type} {op : SysM α} (body : Files.WriteActions.KernelKeeps Tracked op) :
    Files.WriteActions.KernelKeeps Tracked (growingStacks op) :=
  fun h ran => Installs.retry_fields (P := Tracked) (Q := Tracked)
    (fun _ id a n p kind old => DescriptorStorage.grow old id a n p kind) (fun old act => body old act) h ran

end ProvableZdr.Gate.Proof.Extra.KernelStop.Pid1SocketFiles.BootStorage
