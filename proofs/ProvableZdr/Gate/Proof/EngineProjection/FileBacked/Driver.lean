import ProvableZdr.Gate.Proof.EngineProjection.FileBacked.Kernel
import ProvableZdr.Gate.Proof.Files.WeightsDispatch

namespace ProvableZdr.Gate.Proof.EngineProjectionCases.FileBacked
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls

/-- With no VM, the driver sweep may erase unheld descriptions. Its caller,
address spaces and VM table survive exactly. -/
def sweepTables (k : KernelData) := (memoryTables k,k.tasks,k.current)

theorem sweepSame {ctx last : Context} {space}
    (empty : ctx.kernel.drivers.kvm.vms = {})
    (ran : (Driver.releaseUnheld space).run ctx = .ok ((),last)) : sweepTables last.kernel = sweepTables ctx.kernel := by
  let k := ctx.kernel
  have files : sweepTables k.releaseKvmFiles = sweepTables k := by
    unfold KernelData.releaseKvmFiles
    apply List.foldlRecOn (motive := fun u => sweepTables u = sweepTables k) _ _ rfl
    rintro u prior ⟨fd,f⟩ _
    have vms : u.drivers.kvm.vms = k.drivers.kvm.vms := congrArg (fun p => p.1.2) prior
    have irq (vm) : u.releaseKvmVmIrqfds vm = u := by
      unfold KernelData.releaseKvmVmIrqfds KernelData.kvmVm?
      rw [vms,show k.drivers.kvm.vms = {} from empty]; rfl
    dsimp only
    repeat' first | exact prior | rw [irq] | split
  have table : k.releaseKvmFiles.drivers.kvm.vms = k.drivers.kvm.vms := congrArg (fun p => p.1.2) files
  unfold Driver.releaseUnheld Kvm.releaseUnheld at ran
  simp only [StateT.run_bind,StateT.run_get,pure_bind] at ran
  simp only [bind,Except.bind] at ran
  split at ran <;> try contradiction
  cases ran
  change sweepTables (k.releaseKvm space _) = _
  simp only [KernelData.releaseKvm,table,show k.drivers.kvm.vms.toList = [] by rw [show k.drivers.kvm.vms = {} from empty]; rfl,List.foldl_nil]
  exact files

theorem KernelLayout.release {ctx last : Context} {space} (old : KernelLayout ctx.kernel)
    (ran : (Driver.releaseUnheld space).run ctx = .ok ((),last)) : KernelLayout last.kernel :=
  old.of_spaces (congrArg Prod.fst (sweepSame old.1 ran))

theorem returning {k : KernelData} {nr raw answers cpu r} {f : RawArguments → SysM (BitVec 64)}
    (which : catalog.lookup nr = some (Handler.returning f))
    (body : ∀ {last v}, (f raw).run ⟨k,answers,[],none,cpu⟩ = .ok (v,last) → KernelLayout last.kernel)
    (ran : Syscalls.execute k nr raw answers cpu = .ok r) : KernelLayout r.kernel := by
  obtain ⟨_,last,space,post,run,_,sweep,eq⟩ := Files.dispatch_return which ran
  exact eq ▸ (body run).release sweep

end ProvableZdr.Gate.Proof.EngineProjectionCases.FileBacked
