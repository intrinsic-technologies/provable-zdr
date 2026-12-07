import ProvableZdr.Gate.Proof.Machine.Extra.StopReplies.GroupCleanup
import ProvableZdr.Gate.Proof.Machine.Extra.StopReplies.GroupRelease
import ProvableZdr.Gate.Proof.Machine.Extra.StopReplies.GroupNotify
import ProvableZdr.Gate.Proof.Machine.Extra.StopReplies.Io
import ProvableZdr.Gate.Proof.Machine.Extra.ExitGroupFrame

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.StopReplies
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls Procs

private theorem idle {h s k} : ExitGroupFrame.Idle (Held h s) k ↔ Held h s k :=
  ⟨fun prior => ⟨prior.stop,prior.noStart⟩,fun prior => ⟨prior.stop,prior.noStart⟩⟩

private theorem stage {h s} : ExitGroupFrame.PreservesStage (Held h s) := by
  intro child c last tid task work clear out active old off sel row phase ran
  apply idle.mpr
  have prior := idle.mp old
  cases st : work.stage with
  | cleanup => exact cleanup_stage prior active.handler.facts.waits sel row phase st ran
  | release => exact release_stage active prior sel row phase st ran
  | notify => exact notify_stage active prior off sel row st ran

/-- All stages inside an accepted child exit_group are part of one reply.
The final record uses the original issuing run for every remaining saved entry. -/
theorem exitGroup {h s u tid answers es r} (stop : KernelStop h s) (mi : MachineInv s)
    (noStart : NoStarting s.external) (call : KernelData.PendingSyscall s.external tid) (off : tid ≠ pid1)
    (ran : Syscalls.execute s.external 231 (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r)
    (done_ : Engine.completeSyscall P s tid r = .next u es) : KernelStop (h ++ [⟨s,.reply answers,u,es⟩]) u := by
  let handler : RawArguments → SysM Outcome := fun a => growingStacks (ExitGroup.execute (a.arg1.setWidth 32))
  have which : catalog.lookup 231 = some handler := rfl
  obtain ⟨last,body⟩ := catalog_body_run which ran
  obtain ⟨child,facts⟩ := mi.procs
  have prior := ExitGroupCall.Active.of_machine mi facts
  obtain ⟨cur,found,_⟩ := pendingSyscall_lookup call
  have result : r.outcome = .exits ∧ Held h s last.kernel := by
    apply KernelFrame.stack_retries (Q := fun out k => out = .exits ∧ Held h s k) _ body
    intro c next out grown actual
    have active := grown.induct_state prior (fun _ _ _ _ _ _ hold => hold.grow ..)
    have q := grown.quiet
    have fromStart : Held h s c.kernel := growth stop noStart grown
    obtain ⟨exits,kept⟩ := ExitGroupFrame.group (Q := Held h s) stage
      (fun _ before _ _ p status => idle.mpr ((idle.mp before).commit _ p status))
      active (idle.mpr fromStart) (q.current.trans cur)
      (show c.kernel.task? tid = some call.task by simpa only [KernelData.task?,q.tasks] using found) off actual
    exact ⟨exits,idle.mp kept⟩
  obtain ⟨post,accepted,same⟩ := (privconst% ProvableZdr.Gate.Proof.Machine.Extra.StopReplies.Io
    ProvableZdr.Gate.Proof.Extra.KernelStop.IoExit.raw_exit) which ran result.1
  have eq : last = post := (Prod.mk.inj (Except.ok.inj (body.symm.trans accepted))).2
  have finish := completeSyscall_exits result.1 done_
  have kernel : u.external = last.kernel := finish.1.trans (same.trans (congrArg Context.kernel eq.symm))
  apply change_idle result.2.stop _ finish.2.2
  change u.external = {last.kernel with current := none}
  rw [← kernel,← finish.2.2]

end ProvableZdr.Gate.Proof.Extra.KernelStop.StopReplies
