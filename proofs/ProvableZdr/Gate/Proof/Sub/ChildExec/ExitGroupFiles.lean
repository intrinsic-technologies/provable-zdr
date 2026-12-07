import ProvableZdr.Gate.Proof.Sub.PhaseWindows.ChildExitRead

namespace ProvableZdr.Gate.Proof.Sub.ChildExec
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls KernelFrame Procs

private theorem stageFiles {fs : FileSystem} :
    Extra.ExitGroupFrame.PreservesStage (fun k => k.fileSystem = fs) := by
  intro child c last tid t work clear out active prior off cur found phase run
  change c.kernel.fileSystem = fs at prior
  change last.kernel.fileSystem = fs
  cases st : work.stage with
  | cleanup =>
    obtain ⟨_,mid,next,stores,shape⟩ := exit_cleanup_stores active.handler.facts.waits cur found st run
    rw [shape]
    have memory := MemoryFrame.of_stores stores
    cases memory
    exact prior
  | release =>
    obtain ⟨_,events,released⟩ := exit_release_raw cur found st run
    let marked : KernelData := {c.kernel.modifyTask tid
      (fun task => {task with phase := .exiting {work with stage := .notify}}) with current := none}
    exact (release_spaces (k := marked) ⟨active.handler.noKvm.files,active.handler.noKvm.vms⟩
      (fun sid sock hit => active.sockets sid sock hit) released).fs.trans prior
  | notify =>
    obtain ⟨_,status,reported,events,ret,finish⟩ := exit_notify_exact active.handler.facts off cur found st run
    have first := congrArg (fun view => view.2.2.2.1) ret.rest
    have same := Quiet.ExitNotify.finished rfl finish
    have second := congrArg (fun view => view.2.1) same
    exact second.trans (first.trans prior)

private theorem commitFiles {fs : FileSystem} :
    Extra.ExitGroupFrame.PreservesCommit (fun k => k.fileSystem = fs) := by
  intro child k tid t active prior off row p st
  have stored := KernelFrame.Stored.groupExit k t.process p st (k.threadsInOrder t.process)
  have same := congrArg KernelData.fileSystem stored.fields
  exact same.trans prior

/-- The group commit, the three inline or yielded exit stages, and stack
growth all preserve the filesystem, including inode 7 and the file pages. -/
theorem exitGroup_fileSystem {s : KernelState} {tid answers r} (mi : MachineInv s)
    (call : KernelData.PendingSyscall s.external tid) (other : tid ≠ pid1)
    (nr : Engine.syscallNumber call.entry.context = 231)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) :
    r.kernel.fileSystem = s.external.fileSystem := by
  obtain ⟨child,facts⟩ := mi.procs
  obtain ⟨cur,row,_⟩ := pendingSyscall_lookup call
  rw [nr] at ran
  let raw := Engine.syscallArguments call.entry.context
  have which : catalog.lookup 231 = some (fun a => growingStacks (ExitGroup.execute (a.arg1.setWidth 32))) := rfl
  unfold Syscalls.execute at ran
  rw [which] at ran
  obtain ⟨last,accepted,kernel⟩ := Walk.runOutcome_ok ran
  unfold withDriverReleaseOnReturn at accepted
  obtain ⟨out,mid,body,tail⟩ := run_bind_ok accepted
  have start : ExitGroupCall.Active child s.external := .of_machine mi facts
  obtain ⟨rfl,fs⟩ := Walk.retry_exit (body := ExitGroup.execute (raw.arg1.setWidth 32))
    (ctx := ⟨s.external,answers,[],none,Engine.cpuInfo P⟩)
    (P := fun k => ExitGroupCall.Active child k ∧ k.current = some tid ∧
      k.task? tid = some call.task ∧ k.fileSystem = s.external.fileSystem)
    (Q := fun out k => out = .exits ∧ k.fileSystem = s.external.fileSystem)
    (fun k id addr n perm kind h => ⟨h.1.grow .., by unfold StackGrowth.grow; split <;> exact h.2.1,
      by have q := Quiet.grow k id addr n perm kind; simpa only [KernelData.task?,q.tasks] using h.2.2.1,
      by unfold StackGrowth.grow; split <;> exact h.2.2.2⟩)
    (fun h run => Extra.ExitGroupFrame.group (Q := fun k => k.fileSystem = s.external.fileSystem)
      stageFiles commitFiles h.1 h.2.2.2 h.2.1 h.2.2.1 other run)
    ⟨start,cur,row,rfl⟩ body
  obtain ⟨_,midEq⟩ := Prod.mk.inj (Except.ok.inj tail)
  rw [kernel,← midEq]; exact fs

end ProvableZdr.Gate.Proof.Sub.ChildExec
