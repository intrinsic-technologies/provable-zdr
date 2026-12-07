import ProvableZdr.Gate.Contracts.Socket.KeepsDefs
import ProvableZdr.Gate.Contracts.Socket.Keeps.LowCommon
import ProvableZdr.Gate.Proof.Files.Random
import ProvableZdr.Gate.Proof.Files.RandomTables
import ProvableZdr.Gate.Contracts.Socket.Keeps.HighCommon

/-! # Socket reply leaves `keeps_n`, numbers 57-318 -/

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls
open Files

namespace SocketReply

theorem keeps_57 : ExecuteKeeps 57 := by
  exact High.returning (body := fun _ => Fork.execute) rfl (fun _ => High.forkBody)

theorem keeps_59 : ExecuteKeeps 59 := by
  exact Low.IO.dispatchNonrestore (handler := fun raw => growingStacks (Execve.execute raw)) rfl High.execve

theorem keeps_61 : ExecuteKeeps 61 := by
  exact Low.IO.dispatch (handler := fun raw => growingStacks (Wait4.execute raw)) rfl
    (fun _ => Low.IO.retry (High.waitBody _))

theorem keeps_62 : ExecuteKeeps 62 := by
  exact Low.IO.dispatch (handler := Kill.execute) rfl High.killBody

theorem keeps_117 : ExecuteKeeps 117 := by
  exact High.returning (body := Setresid.execute .user) rfl (fun _ => High.setresid _ _)

theorem keeps_119 : ExecuteKeeps 119 := by
  exact High.returning (body := Setresid.execute .group) rfl (fun _ => High.setresid _ _)

theorem keeps_158 : ExecuteKeeps 158 := by
  exact High.returning (body := fun raw => growingStacks (ArchPrctl.execute (raw.arg1.setWidth 32) raw.arg2)) rfl
    (fun _ => High.retry (High.archBody _ _))

theorem keeps_218 : ExecuteKeeps 218 := by
  exact High.returning (body := fun raw => SetTidAddress.execute raw.arg1) rfl (fun _ => High.setTid _)

theorem keeps_228 : ExecuteKeeps 228 := by
  exact High.returning (body := fun raw => growingStacks (Time.ClockGettime.execute (.decode raw))) rfl
    (fun _ => High.retry (High.clockBody _))

theorem keeps_230 : ExecuteKeeps 230 := by
  exact Low.IO.dispatch (handler := fun raw => growingStacks (Time.Nanosleep.execute (.decode raw))) rfl
    (fun _ => Low.IO.retry (High.sleepBody _))

theorem keeps_231 : ExecuteKeeps 231 := by
  exact Low.IO.dispatch (handler := fun raw => growingStacks (ExitGroup.execute (raw.arg1.setWidth 32))) rfl
    (fun _ => Low.IO.retry (High.groupBody _))

theorem keeps_293 : ExecuteKeeps 293 := by
  exact High.returning (body := fun raw => growingStacks (Pipe.create raw.arg1 (raw.arg2.setWidth 32))) rfl
    (fun _ => High.retry (High.pipeBody _ _))

theorem keeps_302 : ExecuteKeeps 302 := by
  exact High.returning (body := fun raw => growingStacks (Prlimit64.execute (.decode raw))) rfl
    (fun _ => High.retry (High.limitBody _))

theorem keeps_318 : ExecuteKeeps 318 := by
  intro k raw answers cpu r sockets actions ok
  obtain ⟨frame, v, ret⟩ := getrandom_dispatch ok
  exact ⟨protocols_of_sockets sockets frame.sockets,
    actions_of_processes actions (getrandom_dispatch_processes ok).2.1,
    returns_no_restore ret⟩

end SocketReply

end ProvableZdr.Gate.Proof
