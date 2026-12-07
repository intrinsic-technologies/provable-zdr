import ProvableZdr.Gate.Proof.CrossTask
import ProvableZdr.Gate.Proof.Machine.Extra.ChildSignal
import ProvableZdr.Gate.Proof.Machine.Extra.DupChannels

namespace ProvableZdr.Gate.Proof.Extra.ChildTrack
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs Syscalls

def setresNumber : Setresid.Kind → BitVec 64
  | .user => 117
  | .group => 119

/-- Both credential syscalls either keep the kernel or replace just the
selected task's credentials. This includes the dispatcher's driver sweep. -/
theorem credentials_dispatch {k : KernelData} {tid raw answers cpu result}
    (kind : Setresid.Kind) (free : VM.NoKvm k) (call : KernelData.PendingSyscall k tid)
    (run : Syscalls.execute k (setresNumber kind) raw answers cpu = .ok result) :
    ∃ v, result.outcome = .returns v ∧ (result.kernel = k ∨
      ∃ creds, result.kernel = k.setTask tid {call.task with credentials := creds}) := by
  have which : catalog.lookup (setresNumber kind) = some (Handler.returning (Setresid.execute kind)) := by
    cases kind <;> rfl
  obtain ⟨v,last,space,post,body,out,sweep,kernel⟩ := Files.dispatch_return which run
  have found := (pendingSyscall_lookup call).2.1
  have row : k.currentTask? = some call.task := by simp only [KernelData.currentTask?,call.selected,found,Option.bind_some]
  have effect := (privconst% ProvableZdr.Gate.Proof.CrossTask ProvableZdr.Gate.Proof.setresidKernel) call.selected row body
  have clean : VM.NoKvm last.kernel := by
    rcases effect with h | ⟨_,h⟩ <;> rw [h] <;> exact ⟨free.files,free.vms⟩
  change Kvm.releaseUnheld space last = .ok ((),post) at sweep
  rw [VM.releaseUnheld_run_of_allKvmReferenced _ _ clean.allKvmReferenced] at sweep
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Except.ok.inj sweep)
  exact ⟨v,out,kernel ▸ effect⟩

/-- A credential update retains the saved syscall phase, descriptor table
identity, address space and physical backing for the returning child. -/
theorem credentials_frame {s : KernelState} {k : KernelData} {tid}
    (mi : MachineInv s) (call : KernelData.PendingSyscall s.external tid)
    (change : k = s.external ∨ ∃ creds, k = s.external.setTask tid {call.task with credentials := creds}) :
    ReturnFrame s.external k ∧ Files.DeliveryReady k ∧ Procs.TaskLeaders k := by
  have initial := Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions
  have leaders := mi.procs.choose_spec.leaders
  rcases change with rfl | ⟨creds,rfl⟩
  · exact ⟨.refl _,initial,leaders⟩
  · let t := {call.task with credentials := creds}
    have found := (pendingSyscall_lookup call).2.1
    have frame : ReturnFrame s.external (s.external.setTask tid t) := by
      refine ⟨?_,rfl,rfl,rfl,rfl,rfl,rfl⟩
      intro id
      rw [task?_setTask]
      split
      · subst id; rw [found]; rfl
      · rfl
    refine ⟨frame,⟨initial.root,?_,initial.actions⟩,frame.leaders leaders⟩
    change ((s.external.setTask tid t).task? pid1).map Task.process = _
    rw [task?_setTask]
    split
    · subst tid; simpa only [found,Option.map_some] using initial.init
    · exact initial.init

end ProvableZdr.Gate.Proof.Extra.ChildTrack
