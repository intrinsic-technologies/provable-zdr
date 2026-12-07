import ProvableZdr.Gate.Contracts.Socket.Keeps.LowCommon
import ProvableZdr.Gate.Proof.ProcFrames
import ProvableZdr.Gate.Proof.Files.SocketClose
import ProvableZdr.Gate.Proof.Files.DupDispatch
import ProvableZdr.Gate.Contracts.Attempt.Wait
import ProvableZdr.Gate.Proof.Files.ProtocolDispatch

/-! # Socket reply leaves `keeps_n`, numbers 0-42 -/

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls
open Files

namespace SocketReply

theorem keeps_0 : ExecuteKeeps 0 := by
  exact Low.IO.dispatch (handler := fun raw => growingStacks
    (LinuxUser.Syscalls.Files.Read.execute (.decode raw))) rfl (fun _ => Low.IO.retry (Low.IO.readBody _))

theorem keeps_1 : ExecuteKeeps 1 := by
  exact Low.IO.dispatch (handler := fun raw => growingStacks
    (LinuxUser.Syscalls.Files.Write.execute (.decode raw))) rfl (fun _ => Low.IO.retry (Low.IO.writeBody _))

theorem keeps_2 : ExecuteKeeps 2 := by
  intro k raw answers cpu r protocols actions ran
  obtain ⟨_, sockets, _, processes, v, returned⟩ := open_dispatch_process_tables ran
  exact ⟨protocols_of_sockets protocols sockets, actions_of_processes actions processes,
    returns_no_restore returned⟩

theorem keeps_3 : ExecuteKeeps 3 := by
  intro k raw answers cpu r protocols actions ran
  obtain ⟨tables, v, returned⟩ := ProcOpen.close_dispatch_frames protocols ran
  exact ⟨(close_dispatch_survivors protocols ran).protocols protocols,
    actions_of_processes actions (congrArg (fun t => t.1.1) tables), returns_no_restore returned⟩

theorem keeps_8 : ExecuteKeeps 8 := by
  exact Low.returning (body := fun raw => LinuxUser.Syscalls.Files.Lseek.execute (.decode raw))
    rfl (fun _ k => Low.seekBody k _)

theorem keeps_9 : ExecuteKeeps 9 := by
  exact Low.returning (body := fun raw => Memory.Mmap.execute (.decode raw))
    rfl (fun _ k => Low.mmapBody k _)

theorem keeps_10 : ExecuteKeeps 10 := by
  apply Low.returning (body := fun raw => Memory.Mprotect.execute (.decode raw)) rfl
  intro raw origin
  unfold Memory.Mprotect.execute
  have choice n errors : Walk.Reads (Memory.RangeChoice.read n errors) := by
    unfold Memory.RangeChoice.read
    repeat' reads_step
  repeat' first
    | with_reducible apply Low.reads (choice ..)
    | (apply Low.effect; unfold Memory.Mprotect.effect Memory.Mprotect.protect
       repeat' first | assumption | split)
    | low_step

theorem keeps_11 : ExecuteKeeps 11 := by
  apply Low.returning (body := fun raw => Memory.Munmap.execute (.decode raw)) rfl
  intro raw origin
  unfold Memory.Munmap.execute
  have choice space args : Walk.Reads (Memory.Munmap.Choice.read space args) := by
    unfold Memory.Munmap.Choice.read
    repeat' reads_step
  repeat' first
    | with_reducible apply Low.reads (choice ..)
    | (apply Low.effect; unfold Memory.Munmap.effect
       repeat' first | assumption | split)
    | low_step

theorem keeps_12 : ExecuteKeeps 12 := by
  apply Low.returning (body := fun raw => Memory.Brk.execute (.decode raw)) rfl
  intro raw k
  -- lean-x86: the data-limit refusal is pure; the reply answers through `Choice.read`.
  have choice (unresolved crosses : Bool) : Walk.Reads (Memory.Brk.Choice.read unresolved crosses) := by
    unfold Memory.Brk.Choice.read
    repeat' reads_step
  unfold Memory.Brk.execute
  repeat' first
    | with_reducible apply Low.reads (choice ..)
    | (apply Low.update; intro; rfl)
    | low_step

theorem keeps_16 : ExecuteKeeps 16 := by
  exact Low.IO.dispatch (handler := fun raw => growingStacks (Ioctl.execute (.decode raw))) rfl
    (fun _ => Low.IO.retry (Low.IO.ioctlBody _))

theorem keeps_19 : ExecuteKeeps 19 := by
  exact Low.IO.dispatch (handler := fun raw => growingStacks
    (LinuxUser.Syscalls.Files.Readv.execute (.decode raw))) rfl (fun _ => Low.IO.retry (Low.IO.readvBody _))

theorem keeps_20 : ExecuteKeeps 20 := by
  exact Low.IO.dispatch (handler := fun raw => growingStacks
    (LinuxUser.Syscalls.Files.Writev.execute (.decode raw))) rfl (fun _ => Low.IO.retry (Low.IO.writevBody _))

theorem keeps_33 : ExecuteKeeps 33 := by
  intro k raw answers cpu r protocols actions ran
  obtain ⟨frame, _, _⟩ := dup2_dispatch protocols ran
  have which : catalog.lookup 33 = some (Handler.returning fun raw =>
      LinuxUser.Syscalls.Files.Dup2.execute (.decode raw)) := rfl
  obtain ⟨v, last, _, _, handler, returned, sweep, eq⟩ := dispatch_return which ran
  have processes : last.kernel.processes = k.processes := by
    rcases Dup.body _ handler with same | ⟨table, fd, entry, placement⟩
    · rw [same]
    · rcases placement with same | ⟨file, es, released⟩
      · rw [same]; rfl
      · exact congrArg (fun t => t.1.1) (ProcOpen.release_checked_tables
          (k := k.modifyFileTable table (·.insert fd entry)) protocols released)
  exact ⟨frame.survivors.protocols protocols,
    actions_of_processes actions (eq ▸ (driver_processes sweep).trans processes),
    returns_no_restore returned⟩

theorem keeps_34 : ExecuteKeeps 34 := by
  intro k raw answers cpu r protocols actions ran
  change Syscalls.execute k 34 raw answers cpu = .ok r at ran
  have which : catalog.lookup 34 = some (fun _ => Pause.execute) := rfl
  unfold Syscalls.execute at ran
  rw [which] at ran
  unfold runOutcome at ran
  dsimp only [bind, Except.bind] at ran
  split at ran <;> try contradiction
  rename_i pair done_
  obtain ⟨out, last⟩ := pair
  split at ran <;> try contradiction
  cases ran
  unfold withDriverReleaseOnReturn at done_
  obtain ⟨out, mid, body, finished⟩ := Contracts.Attempt.run_bind_ok done_
  obtain ⟨rfl, tid, task, entry, _, _, _, kernel⟩ := Contracts.Attempt.block_run_frame body
  cases finished
  exact ⟨protocols_of_sockets protocols (kernel ▸ rfl), actions_of_processes actions (kernel ▸ rfl),
    fun _ _ => nofun⟩

theorem keeps_42 : ExecuteKeeps 42 := by
  intro k raw answers cpu r protocols actions ran
  exact ⟨connect_dispatch_protocols protocols ran,
    actions_of_processes actions (Low.Connect.processes protocols ran),
    (Handlers.connect protocols ran).2.1⟩

end SocketReply

end ProvableZdr.Gate.Proof
