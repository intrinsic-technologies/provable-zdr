import ProvableZdr.Gate.Proof.Sub.ParkedPid1.ParkedSocketRelease

namespace ProvableZdr.Gate.Proof.Sub.ParkedPid1.ParkedSocket
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls Procs Walk KernelFrame Extra.KernelStop

private theorem retiredTables {k : KernelData} (valid : ReleaseTables k) (tid pid) :
    ReleaseTables (VM.retireExitTask k tid pid) := by
  unfold VM.retireExitTask KernelData.rememberLeader KernelData.retireSignalTarget
  repeat' first | exact valid.frame rfl rfl rfl rfl | split | dsimp only [Id.run]

private theorem exitStage : Extra.ExitGroupFrame.PreservesStage ReleaseTables := by
  intro child c l tid task work clear out active old off current found _ ran
  have prior : ReleaseTables c.kernel := old.frame rfl rfl rfl rfl
  suffices tables : ReleaseTables l.kernel from tables.frame (u := {l.kernel with current := none}) rfl rfl rfl rfl
  cases st : work.stage with
  | cleanup =>
    obtain ⟨_,_,_,mem,eq⟩ := exit_cleanup_body active.handler.facts current found st ran
    rw [eq]
    cases mem
    exact prior.frame rfl rfl rfl rfl
  | release =>
    obtain ⟨k, answers, events, growths, cpu⟩ := c
    rw [VM.exit_release_run k tid task work clear answers events growths cpu current found st] at ran
    let marked := VM.finishExitStage k tid work .notify
    cases released : marked.releaseDeparted [task] with
    | error err =>
      rw [show (VM.finishExitStage k tid work .notify).releaseDeparted [task] = _ from released] at ran
      contradiction
    | ok u =>
      rw [show (VM.finishExitStage k tid work .notify).releaseDeparted [task] = _ from released] at ran
      cases ran
      exact (release_departed_files (prior.frame (u := marked) rfl rfl rfl rfl)
        (KernelData.releaseDepartedE_of_ok released)).tables
  | notify =>
    obtain ⟨_,_,_,_,report,finish⟩ := exit_notify_exact active.handler.facts off current found st ran
    have choices := report.finish_choices active.handler.facts active.init active.quiet active.handler.ready.actions off finish
    have retired := retiredTables prior tid task.process
    rcases choices with eq | eq <;> rw [eq] <;> exact retired.frame rfl rfl rfl rfl

private theorem exitCommit : Extra.ExitGroupFrame.PreservesCommit ReleaseTables := by
  intro child k tid task active old off found proc status
  have eq := (KernelFrame.Stored.groupExit k task.process proc status (k.threadsInOrder task.process)).fields
  have files := congrArg KernelData.openFiles eq
  have pipes := congrArg KernelData.pipes eq
  have sockets := congrArg KernelData.sockets eq
  have vms := congrArg (fun k : KernelData => k.drivers.kvm) eq
  exact old.frame files pipes sockets vms

theorem groupTables {h s tid answers r} (src : SourceFacts h s)
    (call : KernelData.PendingSyscall s.external tid) (child : tid ≠ pid1)
    (nr : Engine.syscallNumber call.entry.context = 231)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) :
    ReleaseResult s.external r.kernel := by
  obtain ⟨childId,facts⟩ := src.machine.procs
  obtain ⟨cur,found,_⟩ := pendingSyscall_lookup call
  rw [nr] at ran
  apply dispatchRelease (op := fun a => growingStacks (ExitGroup.execute (a.arg1.setWidth 32))) rfl _ ran
  intro last out body
  apply Or.inr
  apply backed_of_files
  apply ReleaseTables.files
  apply stack_retries (Q := fun _ k => ReleaseTables k) _ body
  intro c l o growth one
  have active := growth.induct_state (ExitGroupCall.Active.of_machine src.machine facts) (fun _ _ _ _ _ _ h => h.grow ..)
  have pre := releaseGrowth growth (releaseSource src)
  have q := growth.quiet
  have frame := Extra.ExitGroupFrame.group (Q := ReleaseTables) exitStage exitCommit active
    (pre.frame rfl rfl rfl rfl) (q.current.trans cur) (task := call.task)
    (by simpa only [KernelData.task?,q.tasks] using found) child one
  exact frame.2.frame rfl rfl rfl rfl

end ProvableZdr.Gate.Proof.Sub.ParkedPid1.ParkedSocket
