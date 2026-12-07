import ProvableZdr.Gate.Proof.Machine.Extra.IoFrames.ModelWriteEffect
import ProvableZdr.Gate.Proof.Machine.Extra.IoFrames.ModelWriteSource
import ProvableZdr.Gate.Proof.Files.ModelWriteBuffer

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.IoFrames
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open LinuxUser.Syscalls.Files Sub.IoRetry

private theorem writeOwn {c : Context} {task : Task} {f : OpenFile} (a : Write.Arguments)
    (current : c.kernel.currentTask? = some task)
    (target : f.target = .file 7) (desc : Files.WriteDescription c.kernel a.descriptor.toNat f)
    (drop : ∀ ref : Context, ref.kernel = c.kernel → SendSignal.sendFileSizeSignal ref = .ok ((),ref))
    {sid start n rem} (failed : (Write.execute a).run c = .error (.input (.grewStack sid start n rem))) :
    sid = task.space.val := by
  cases space : c.kernel.space? task.space with
  | some sp => exact (Files.ModelWrite.regular_at a drop target desc c rfl _ _ _ _ failed task sp current space).1
  | none =>
    have missing : c.kernel.currentSpace? = none := by simp [KernelData.currentSpace?,current,space]
    unfold Write.execute getFileTable getAddressSpace at failed
    simp only [StateT.run_bind,StateT.run_get,pure_bind] at failed
    cases table : c.kernel.currentFileTable? <;> rw [table] at failed <;>
      simp only [StateT.run_pure,pure_bind,missing] at failed <;> cases failed

private structure Attempt (s : KernelState) (sp : AddressSpaceId) (fd : Nat) (f : OpenFile) (k : KernelData) : Prop where
  growth : KernelFrame.Grows s.external k
  own : Grown sp s.external k
  view : Files.writeSignalView k = Files.writeSignalView s.external
  clean : VM.NoKvm k
  descriptor : Files.WriteDescription k fd f

/-- A regular write may retry after growing PID 1's own stack. Synchronization
of the model file leaves the other spaces and all executables unchanged. -/
theorem model_write_reply {h s w raw answers r} {f : OpenFile}
    (inv : Invariant installed h s w) (mi : MachineInv s)
    (call : KernelData.PendingSyscall s.external pid1) (domain : ProcessDomain s.external none)
    (target : f.target = .file 7) (fd : Files.WriteDescription s.external (raw.arg1.setWidth 32).toNat f)
    (ran : Syscalls.execute s.external 1 raw answers (Engine.cpuInfo P) = .ok r) :
    RowsSocketsDescriptions r.outcome pid1 raw s.external r.kernel := by
  let a := Write.Arguments.decode raw
  have safe : WriteUnmapped s.external := fun sz pages eq => (mi.file7.vm sz pages eq).noMappings domain
  have drops := Files.ModelWrite.size_signal_dropped mi.pid1.pid1Process mi.pid1.pid1Quiet call.selected mi.defaultActions
  let T := Attempt s call.task.space a.descriptor.toNat f
  let post := fun u => TransferFrame s.external u ∧ VM.NoKvm u
  obtain ⟨_,last,space,_,_,⟨frame,clean⟩,_,sweep,result⟩ := Files.write_dispatch_return
    (property := fun _ => post) ran (fun {out last} run => by
      apply KernelFrame.stack_retries_with (S := T) (Q := fun out k => ∃ v, out = .returns v ∧ post k)
        (show T s.external from ⟨.refl,.refl _ _,rfl,inv.endpoint.noKvm,fd⟩) _ _ run
      · intro c id start count rem stack prior failed boundary
        have selected : c.kernel.currentTask? = some call.task := by
          rw [KernelData.currentTask?,prior.own.current,call.selected,Option.bind_some]
          rw [show c.kernel.task? pid1 = s.external.task? pid1 from by simp only [KernelData.task?,prior.own.tasks]]
          exact Option.get_mem call.present
        have owner := writeOwn a selected target prior.descriptor (fun ref eq => drops ref (eq ▸ prior.view)) failed
        have spaceEq : (⟨id⟩ : AddressSpaceId) = call.task.space := congrArg AddressSpaceId.mk owner
        refine ⟨prior.growth.grow _ _ _ _ boundary,?_,?_,?_,prior.descriptor.grow _ _ _ _ _⟩
        · rw [spaceEq]
          exact prior.own.trans (.grow ..)
        · unfold StackGrowth.grow
          split <;> exact prior.view
        · unfold StackGrowth.grow
          split <;> exact ⟨prior.clean.files,prior.clean.vms⟩
      · intro c after out prior ok
        obtain ⟨v,tag,frame,clean⟩ := modelWriteBody a (safe.grows prior.growth prior.own.fs)
          prior.clean target prior.descriptor (fun ref eq => drops ref (eq.trans prior.view)) ok
        exact ⟨v,tag,(TransferFrame.growth call prior.own prior.growth.quiet.host).trans frame,clean⟩)
  have idle : (Driver.releaseUnheld space).run last = .ok ((),last) :=
    VM.releaseUnheld_run_of_allKvmReferenced space last clean.allKvmReferenced
  rw [idle] at sweep
  cases sweep
  intro _
  rw [result]
  exact TransferFrame.afterGrowth call (.refl _ _) rfl frame raw mi.sockets

end ProvableZdr.Gate.Proof.Extra.KernelStop.IoFrames
