import ProvableZdr.Gate.Proof.Files.SocketInstall
import ProvableZdr.Gate.Proof.Files.OpenExecution

namespace ProvableZdr.Gate.Proof.Files
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls

/-- The file and socket effects and the task table consulted on return to user mode. -/
private def view (k : KernelData) := (k.sockets,k.fileSystem,k.backing,k.tasks,k.fsContexts,k.processes)

private theorem consume (k : KernelData) (id : OpenFileId) :
    view (k.consumeEventfdCounter id).2 = view k := by
  unfold KernelData.consumeEventfdCounter
  repeat first | rfl | split

private theorem irq (k : KernelData) (vm : KvmVmId) : view (k.releaseKvmVmIrqfds vm) = view k := by
  unfold KernelData.releaseKvmVmIrqfds
  split
  · rfl
  · apply List.foldlRecOn (motive := fun u => view u = view k) _ _ rfl
    intro u before reg _
    dsimp only
    split <;> exact (consume u reg.openFileId).trans before

/-- Releasing a KVM VM's IRQ registrations preserves the file tree, the tasks
and their filesystem contexts. -/
theorem irq_release_creation_tables (k : KernelData) (vm : KvmVmId) :
    let u := k.releaseKvmVmIrqfds vm
    (u.fileSystem,u.tasks,u.fsContexts) = (k.fileSystem,k.tasks,k.fsContexts) :=
  congrArg (fun v => (v.2.1,v.2.2.2.1,v.2.2.2.2.1)) (irq k vm)

private theorem release (k : KernelData) (space : AddressSpaceId) («slots» : KvmVmId → Bool) :
    view (k.releaseKvm space «slots») = view k := by
  have files : view k.releaseKvmFiles = view k := by
    unfold KernelData.releaseKvmFiles
    apply List.foldlRecOn (motive := fun u => view u = view k) _ _ rfl
    rintro u prior ⟨id,f⟩ _
    dsimp only
    repeat first | exact prior | exact (irq u _).trans prior | split
  unfold KernelData.releaseKvm
  apply List.foldlRecOn (motive := fun u => view u = view k) _ _ files
  rintro u prior ⟨id,vm⟩ _
  dsimp only
  split
  · exact prior
  · unfold KernelData.destroyKvmVm
    split <;> first | exact prior | split <;> exact prior

private theorem driver_view {ctx last : Context} {space : AddressSpaceId}
    (ran : (Driver.releaseUnheld space).run ctx = .ok ((),last)) :
    view last.kernel = view ctx.kernel := by
  unfold Driver.releaseUnheld Kvm.releaseUnheld at ran
  simp only [StateT.run_bind,StateT.run_get,pure_bind] at ran
  simp only [bind,Except.bind] at ran
  split at ran
  · contradiction
  · rename_i pair parsed
    cases ran
    exact release ctx.kernel space (fun id => !pair.1.contains id)

theorem driver_frame {ctx last : Context} {space : AddressSpaceId}
    (ran : (Driver.releaseUnheld space).run ctx = .ok ((),last)) :
    last.kernel.sockets = ctx.kernel.sockets ∧ last.kernel.fileSystem = ctx.kernel.fileSystem ∧
      last.kernel.backing = ctx.kernel.backing := by
  have eq := driver_view ran
  exact ⟨congrArg Prod.fst eq,congrArg (fun v => v.2.1) eq,congrArg (fun v => v.2.2.1) eq⟩

theorem driver_tasks {ctx last : Context} {space : AddressSpaceId}
    (ran : (Driver.releaseUnheld space).run ctx = .ok ((),last)) : last.kernel.tasks = ctx.kernel.tasks :=
  congrArg (fun v => v.2.2.2.1) (driver_view ran)

theorem driver_fs_contexts {ctx last : Context} {space : AddressSpaceId}
    (ran : (Driver.releaseUnheld space).run ctx = .ok ((),last)) : last.kernel.fsContexts = ctx.kernel.fsContexts :=
  congrArg (fun v => v.2.2.2.2.1) (driver_view ran)

theorem driver_processes {ctx last : Context} {space : AddressSpaceId}
    (ran : (Driver.releaseUnheld space).run ctx = .ok ((),last)) : last.kernel.processes = ctx.kernel.processes :=
  congrArg (fun v => v.2.2.2.2.2) (driver_view ran)

local macro "bindOk" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `ProvableZdr.Gate.Proof.Files.OpenExecution `ProvableZdr.Gate.Proof.Files.bind_ok))

/-- Invert a successful value-returning dispatch through both the syscall handler
and the driver sweep performed before returning to user space. -/
theorem dispatch_return {k nr raw answers cpu result body}
    (which : catalog.lookup nr = some (Handler.returning body))
    (done : Syscalls.execute k nr raw answers cpu = .ok result) :
    ∃ v last space post, (body raw).run ⟨k,answers,[],none,cpu⟩ = .ok (v,last) ∧
      result.outcome = .returns v ∧ (Driver.releaseUnheld space).run last = .ok ((),post) ∧
      result.kernel = post.kernel := by
  unfold Syscalls.execute at done
  rw [which] at done
  unfold runOutcome at done
  dsimp only [bind,Except.bind] at done
  split at done <;> try contradiction
  rename_i returned eq
  obtain ⟨out,ctx⟩ := returned
  split at done <;> try contradiction
  cases done
  unfold withDriverReleaseOnReturn Handler.returning at eq
  obtain ⟨middle,mid,bodyRan,rest⟩ := bindOk eq
  rw [StateT.run_map] at bodyRan
  cases handler : (body raw).run ⟨k,answers,[],none,cpu⟩ with
  | error stop => rw [handler] at bodyRan; contradiction
  | ok pair =>
    obtain ⟨v,last⟩ := pair
    rw [handler] at bodyRan
    cases bodyRan
    obtain ⟨task,pre,taskRan,releaseThen⟩ := bindOk rest
    unfold getCurrentTask at taskRan
    simp only [StateT.run_bind,StateT.run_get,pure_bind] at taskRan
    split at taskRan <;> try contradiction
    cases taskRan
    obtain ⟨⟨⟩,post,actual,h⟩ := bindOk releaseThen
    cases h
    exact ⟨v,last,_,_,rfl,rfl,actual,rfl⟩

/-- Classify a successful catalog dispatch of a value-returning syscall. The final
driver release keeps the socket table, filesystem tree and backing from the handler. -/
theorem dispatch_effect {k nr raw answers cpu result body}
    (which : catalog.lookup nr = some (Handler.returning body))
    (done : Syscalls.execute k nr raw answers cpu = .ok result) :
    ∃ v last, (body raw).run ⟨k,answers,[],none,cpu⟩ = .ok (v,last) ∧
      result.outcome = .returns v ∧ result.kernel.sockets = last.kernel.sockets ∧
      result.kernel.fileSystem = last.kernel.fileSystem ∧ result.kernel.backing = last.kernel.backing := by
  obtain ⟨v,last,space,post,ran,out,sweep,eq⟩ := dispatch_return which done
  exact ⟨v,last,ran,out,eq ▸ driver_frame sweep⟩

/-- The full syscall-number dispatch, including fd installation and the return-time
driver sweep, preserves VSOCK-only sockets for the release's socket arguments. -/
theorem socket_dispatch_protocols {k raw answers cpu result}
    (family : raw.arg1 = 40) (type : raw.arg2 = 0x80001) (protocol : raw.arg3 = 0)
    (old : OnlyVsockSockets k) (ran : Syscalls.execute k 41 raw answers cpu = .ok result) :
    OnlyVsockSockets result.kernel := by
  have which : catalog.lookup 41 = some (Handler.returning (fun raw =>
      Socket.Create.execute (Socket.Create.Arguments.decode raw))) := rfl
  obtain ⟨v,last,body,_,sockets,_⟩ := dispatch_effect which ran
  have all := socket_call_protocols family type protocol old body
  intro id sock found
  apply all id sock
  simpa only [KernelData.socket?,sockets] using found

end ProvableZdr.Gate.Proof.Files
