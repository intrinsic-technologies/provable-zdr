import ProvableZdr.Gate.Proof.Files.ReleaseReferences
import ProvableZdr.Gate.Proof.Files.SocketClose

namespace ProvableZdr.Gate.Proof.Files
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files

private theorem release_socket_references {k : KernelData} {n} (old : BoundedReferences n k)
    (_id : SocketId) : BoundedReferences n { k with sockets.sockets := k.sockets.sockets.erase _id } :=
  ⟨old.tree,old.cwd,old.opened,old.spaces,old.execs⟩

/-- Checked final release, whether the description is still held, its last
pipe reader/writer disappears, or the last VSOCK description closes. -/
theorem release_open_references {k u : KernelData} {fd es n}
    (old : BoundedReferences n k) (_protocols : OnlyVsockSockets k)
    (ran : k.releaseOpenFileCheckedE fd = .ok (u,es)) : BoundedReferences n u := by
  obtain ⟨-, rfl, -⟩ := KernelData.releaseOpenFileCheckedE_ok ran
  rw [KernelData.releaseOpenFile_eq]
  split
  · exact old
  · have released := release_resource_references old fd
    split
    · exact release_socket_references released _
    all_goals exact released

/-- The actual syscall-3 handler and its driver sweep keep every live inode
reference within the original bound, for arbitrary issuing tasks. -/
theorem close_dispatch_references {k raw answers cpu result n}
    (old : BoundedReferences n k) (protocols : OnlyVsockSockets k)
    (ran : Syscalls.execute k 3 raw answers cpu = .ok result) : BoundedReferences n result.kernel := by
  have which : catalog.lookup 3 = some (Handler.returning fun raw =>
    Close.execute (Close.Arguments.decode raw)) := rfl
  obtain ⟨v,last,sid,post,body,_,sweep,eq⟩ := dispatch_return which ran
  rw [eq]
  apply driver_references _ sweep
  obtain same | ⟨table,descriptor,file,events,released⟩ := close_run_release _ body
  · rw [same]; exact old
  · exact release_open_references (k := k.modifyFileTable table (·.erase descriptor))
      ⟨old.tree,old.cwd,old.opened,old.spaces,old.execs⟩ protocols released

end ProvableZdr.Gate.Proof.Files
