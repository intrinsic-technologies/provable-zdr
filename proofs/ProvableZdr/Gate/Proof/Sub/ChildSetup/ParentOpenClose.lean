import ProvableZdr.Gate.Proof.Sub.ChildSetup.PeerChannels
import ProvableZdr.Gate.Proof.Sub.ChildSetup.RetainedResources
import ProvableZdr.Gate.Proof.Machine.Extra.IoFrames.OpenObjects
import ProvableZdr.Gate.Proof.Machine.KernelFrame.DescriptorOpen
import ProvableZdr.Gate.Proof.Files.CloseHistory

namespace ProvableZdr.Gate.Proof.Sub.ChildSetup
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls LinuxUser.Syscalls.Files Extra ChildTrack KernelFrame

private theorem openTable {s : KernelState} {raw answers cpu r id} (mi : MachineInv s)
    (call : KernelData.PendingSyscall s.external pid1) (peer : id ≠ call.task.fileTable)
    (run : Syscalls.execute s.external 2 raw answers cpu = .ok r) : r.kernel.fileTable? id = s.external.fileTable? id := by
  have which : catalog.lookup 2 = some (Handler.returning fun a => growingStacks (Open.execute (.decode a))) := rfl
  obtain ⟨_,last,space,post,body,_,sweep,result⟩ := Files.dispatch_return which run
  change Kvm.releaseUnheld space last = .ok ((),post) at sweep
  rw [VM.releaseUnheld_run_of_allKvmReferenced _ _ (Procs.OpenCall.body_referenced mi body)] at sweep
  cases sweep
  rw [result]
  apply Installs.retry_fields (P := Quiet s.external) (Q := fun k => k.fileTable? id = s.external.fileTable? id)
    (fun g sp a n perm kind held => held.trans (Quiet.grow g sp a n perm kind)) _ (.refl _) body
  intro ctx l v held ran
  obtain ⟨rs,choice,⟨_,read⟩,actual,_⟩ := Files.open_run_effect (request := (Open.Arguments.decode raw).toRequest) ran
  obtain ⟨_,caller,current,_,fileTable,_⟩ := Files.open_resources_of_ok read
  have selected := held.current.trans call.selected
  have who : ctx.kernel.task? pid1 = some call.task := by
    simpa only [KernelData.task?,held.tasks] using (pendingSyscall_lookup call).2.1
  obtain rfl : call.task = caller := by simpa [KernelData.currentTask?,selected,who] using current
  rw [actual]
  rcases Opens.effect_shape choice with quiet | ⟨mid,fd,target,quiet,eq⟩
  · simp only [KernelData.fileTable?,(held.trans quiet).tables]
  · rw [eq,fileTable]
    change (mid.modifyFileTable call.task.fileTable _).fileTable? id = _
    rw [fileTable?_modifyFileTable,ite_eq_right peer]
    simp only [KernelData.fileTable?,(held.trans quiet).tables]

theorem parent_open_channels {s : KernelState} {raw answers cpu r tid t} (mi : MachineInv s) (other : tid ≠ pid1)
    (call : KernelData.PendingSyscall s.external pid1) (found : r.kernel.task? tid = some t)
    (run : Syscalls.execute s.external 2 raw answers cpu = .ok r) :
    ∃ before, s.external.task? tid = some before ∧ PeerChannels s.external r.kernel before t := by
  obtain ⟨tasks,_,contexts,_⟩ := Files.open_dispatch_task_contexts run
  have was : s.external.task? tid = some t := by simpa only [KernelData.task?,tasks] using found
  obtain ⟨files,_,_⟩ := (privconst% ProvableZdr.Gate.Proof.Machine.Extra.IoFrames.OpenObjects
    ProvableZdr.Gate.Proof.Extra.KernelStop.IoFrames.openObjects_dispatch) mi run
  exact ⟨t,was,openTable mi call (mi.childFds.own tid t call.task other was (Option.get_mem call.present)) run,
    by simp only [KernelData.fsContext?,contexts],fun _ _ _ _ _ _ _ hit _ => files _ _ hit⟩

theorem parent_close_channels {s : KernelState} {raw answers cpu r tid t} (mi : MachineInv s) (other : tid ≠ pid1)
    (call : KernelData.PendingSyscall s.external pid1) (found : r.kernel.task? tid = some t)
    (run : Syscalls.execute s.external 3 raw answers cpu = .ok r) :
    ∃ before, s.external.task? tid = some before ∧ PeerChannels s.external r.kernel before t := by
  obtain ⟨_,tasks,contexts,_⟩ := Files.close_dispatch_tables mi.sockets run
  have was : s.external.task? tid = some t := by simpa only [KernelData.task?,tasks] using found
  have apart := mi.childFds.own tid t call.task other was (Option.get_mem call.present)
  refine ⟨t,was,?_⟩
  have which : catalog.lookup 3 = some (Handler.returning fun raw => Close.execute (.decode raw)) := rfl
  obtain ⟨_,last,sp,post,body,_,sweep,eq⟩ := Files.dispatch_return which run
  have seen : s.external.currentTask? = some call.task := by
    simp only [KernelData.currentTask?,call.selected,Option.bind_some,(pendingSyscall_lookup call).2.1]
  rcases Files.close_run_selected _ body with same | ⟨caller,fd,es,atCaller,released⟩
  · change Kvm.releaseUnheld sp last = .ok ((),post) at sweep
    rw [VM.releaseUnheld_run_of_allKvmReferenced _ _ (same ▸ mi.pid1.noKvm.allKvmReferenced)] at sweep
    cases sweep
    rw [eq,same]
    exact ⟨rfl,rfl,fun _ _ _ _ _ _ _ hit _ => hit⟩
  · cases Option.some.inj (seen.symm.trans atCaller)
    let mid := s.external.modifyFileTable call.task.fileTable (·.erase (Close.Arguments.decode raw).descriptor.toNat)
    have free : VM.NoKvm mid := ⟨mi.pid1.noKvm.files,mi.pid1.noKvm.vms⟩
    have rows := release_checked_storage (k := mid) free mi.sockets released
    change Kvm.releaseUnheld sp last = .ok ((),post) at sweep
    rw [VM.releaseUnheld_run_of_allKvmReferenced _ _ rows.free.allKvmReferenced] at sweep
    cases sweep
    have midTab : mid.fileTable? t.fileTable = s.external.fileTable? t.fileTable := by
      simp only [mid,fileTable?_modifyFileTable,ite_eq_right apart]
    refine ⟨?_,by simp only [KernelData.fsContext?,contexts],?_⟩
    · rw [eq]
      exact (show last.kernel.fileTable? t.fileTable = mid.fileTable? t.fileTable by
        simp only [KernelData.fileTable?,(Quiet.releaseChecked (k := mid) mi.sockets released).tables]).trans midTab
    · intro tab n entry file pipe atTab slot opened kind
      rw [eq]
      exact releaseChecked_pipe free mi.sockets released (midTab.trans atTab) slot opened kind

end ProvableZdr.Gate.Proof.Sub.ChildSetup
