import ProvableZdr.Gate.Proof.Files.Dup

namespace ProvableZdr.Gate.Proof.Files
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files

/-- Replacing a descriptor can remove an existing VSOCK socket. The inode tree,
task table and filesystem contexts stay fixed and all file references retain
their original bound. -/
structure DescriptorFrame (k u : KernelData) : Prop where
  tree : u.fileSystem = k.fileSystem
  tasks : u.tasks = k.tasks
  contexts : u.fsContexts = k.fsContexts
  survivors : SocketSurvivors k u
  refs : ∀ {n}, BoundedReferences n k → BoundedReferences n u

private theorem DescriptorFrame.refl (k : KernelData) : DescriptorFrame k k :=
  ⟨rfl,rfl,rfl,.refl _,id⟩

private theorem placement_frame {k u} (old : OnlyVsockSockets k) (placed : Dup.Placement k u) :
    DescriptorFrame k u := by
  rcases placed with rfl | ⟨tab,fd,entry,change⟩
  · exact .refl _
  let updated := k.modifyFileTable tab (·.insert fd entry)
  have frame : DescriptorFrame k updated :=
    ⟨rfl,rfl,rfl,.refl _,fun b => ⟨b.tree,b.cwd,b.opened,b.spaces,b.execs⟩⟩
  rcases change with rfl | ⟨file,es,released⟩
  · exact frame
  · have fields := release_checked_tables (k := updated) old released
    exact ⟨congrArg Prod.fst fields,congrArg (fun p => p.2.1) fields,congrArg (fun p => p.2.2) fields,
      frame.survivors.trans (release_open_survivors old released),fun b =>
        release_open_references (frame.refs b) old released⟩

/-- The actual child setup dup2, including equal, invalid and occupied
descriptors and the checked release of the replaced description. -/
theorem dup2_dispatch {k raw answers cpu r} (prior : OnlyVsockSockets k)
    (ran : Syscalls.execute k 33 raw answers cpu = .ok r) :
    DescriptorFrame k r.kernel ∧ ∃ v, r.outcome = .returns v := by
  have which : catalog.lookup 33 = some (Handler.returning (fun raw => Dup2.execute (Dup2.Arguments.decode raw))) := rfl
  obtain ⟨v,last,_,_,handler,out,sweep,eq⟩ := dispatch_return which ran
  have frame := placement_frame prior (Dup.body _ handler)
  rw [eq]
  have released := driver_frame sweep
  refine ⟨⟨released.2.1.trans frame.tree,(driver_tasks sweep).trans frame.tasks,
    (driver_fs_contexts sweep).trans frame.contexts,?_,fun b => driver_references (frame.refs b) sweep⟩,v,out⟩
  exact fun id sock got => frame.survivors id sock (by simpa only [KernelData.socket?,released.1] using got)

end ProvableZdr.Gate.Proof.Files
