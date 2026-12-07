import ProvableZdr.Gate.Proof.Machine.Extra.ChildExecOffsets
import ProvableZdr.Gate.Proof.Machine.ProcessExecComplete
import ProvableZdr.Gate.Proof.Files.ExecInstall

namespace ProvableZdr.Gate.Proof.Extra.ChildTrack
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUser.Syscalls LinuxUserProofs

private theorem loader_fatal_exits (file : FileId) :
    (privconst% ProvableZdr.Gate.Proof.Files.ExecInstall ProvableZdr.Gate.Proof.Files.ExecInstall.Returns) ((privconst% LinuxUser.Syscalls.Execve LinuxUser.Syscalls.Execve.fatal) file) (· = Outcome.exits) := by
  have exits (pid : ProcessId) (status : ExitStatus) : (privconst% ProvableZdr.Gate.Proof.Files.ExecInstall ProvableZdr.Gate.Proof.Files.ExecInstall.Returns) (Exit.fatal pid status) (· = Outcome.exits) := by
    unfold Exit.fatal
    repeat' first | (rintro _ _ _ ⟨⟩; rfl) | (with_reducible apply (privconst% ProvableZdr.Gate.Proof.Files.ExecInstall ProvableZdr.Gate.Proof.Files.ExecInstall.tail); intro x) | dsimp only | split
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Execve `LinuxUser.Syscalls.Execve.fatal))))
  repeat' first | apply exits | (with_reducible apply (privconst% ProvableZdr.Gate.Proof.Files.ExecInstall ProvableZdr.Gate.Proof.Files.ExecInstall.tail); intro x) | dsimp only

/-- The actual successful exec commit changes the description map only in
the release of the previous task's resources. The cleanup, allocation choice
and loader installation preserve the starting offsets. -/
theorem commit_offsets {ctx last : Context} {tid task entry child work ip sp}
    (h : Procs.HandlerState child ctx.kernel) (net : OnlyVsockSockets ctx.kernel)
    (current : ctx.kernel.current = some tid) (found : ctx.kernel.task? tid = some task)
    (ph : task.phase = .syscall entry) (other : tid ≠ pid1)
    (ran : (Execve.complete work).run ctx = .ok (.executes ip sp,last)) :
    FileOffsets ctx.kernel.openFiles last.kernel.openFiles := by
  have leader := congrArg ProcessId.leaderTid (h.facts.leaders tid task found)
  change task.process.leaderTid = tid at leader
  unfold Execve.complete at ran
  obtain ⟨caller,c1,selected,ran⟩ := run_bind_ok ran
  obtain ⟨eq1,who⟩ := run_getCurrent selected
  rw [eq1] at ran
  clear eq1 selected c1
  obtain rfl : tid = caller := Option.some.inj (current.symm.trans who)
  obtain ⟨running,c2,got,ran⟩ := run_bind_ok ran
  obtain ⟨eq2,cur⟩ := run_getCurrentTask got
  rw [eq2] at ran
  clear eq2 got c2
  obtain rfl : task = running := by simpa [KernelData.currentTask?,current,found] using cur
  have ran := Transfers.run_get_bind ran
  try dsimp only at ran
  have ran := Walk.run_unless ran
  simp only [leader,beq_self_eq_true,ite_true] at ran
  obtain ⟨_,c3,set,ran⟩ := run_bind_ok ran
  obtain ⟨_,c4,cleaned,ran⟩ := run_bind_ok ran
  have cleaned' : (Exit.cleanup tid task (Exit.mmShared c3.kernel tid task)).run c3 = .ok ((),c4) := by
    cases set; exact cleaned
  have start : Procs.HandlerState child c3.kernel ∧ c3.kernel.task? tid = some {task with threadOrder := 0} := by
    cases set; apply Procs.ExecCall.beforeCleanup h other found ph <;> rfl
  have framed := Procs.MemoryFrame.exitCleanup start.1.facts.waits cleaned'
  obtain ⟨_,c5,modded,ran⟩ := run_bind_ok ran
  obtain ⟨_,_,_,_,update⟩ := run_modifyCurrentTask modded
  have state {k u} (f : Procs.MemoryFrame k u) :
      u.openFiles = k.openFiles ∧ u.drivers.kvm = k.drivers.kvm ∧ u.sockets = k.sockets := by cases f; exact ⟨rfl,rfl,rfl⟩
  have kept : c5.kernel.openFiles = ctx.kernel.openFiles ∧ c5.kernel.drivers.kvm = ctx.kernel.drivers.kvm ∧ c5.kernel.sockets = ctx.kernel.sockets := by
    rw [update]
    have eq := state framed
    cases set
    exact eq
  have fatal {c file} (ok : ((privconst% LinuxUser.Syscalls.Execve LinuxUser.Syscalls.Execve.fatal) file).run c =
      .ok (.executes ip sp,last)) : False := nomatch loader_fatal_exits file c last _ ok
  cases work with
  | killed file _ => exact (fatal ran).elim
  | install file exe input choice layout stackLimit interpreter =>
    dsimp only at ran
    obtain ⟨failed,c6,asked,ran⟩ := run_bind_ok ran
    have same := Execs.reads_allocationFailed _ asked
    cases failed with
    | true => exact (fatal ran).elim
    | false =>
      simp only [Bool.false_eq_true,ite_false] at ran
      have ran := Transfers.run_get_bind ran
      obtain ⟨_,c7,table,ran⟩ := run_bind_ok ran
      rw [(Transfers.run_getFileTable table).1] at ran
      obtain ⟨_,_,_,ran⟩ := run_bind_ok ran
      obtain ⟨_,_,_,ran⟩ := run_bind_ok ran
      obtain ⟨u_,_,lifted_,ran⟩ := run_bind_ok ran
      have release := KernelData.releaseDepartedE_of_ok (Execs.run_liftM_gap_ok lifted_).1
      obtain ⟨_,_',setRun_,tail_⟩ := run_bind_ok ran
      rw [setReleased_run] at setRun_
      cases setRun_
      cases tail_
      let origin {k : KernelData} {t : Task} {u events} (_ : k.releaseDepartedE [t] = .ok (u,events)) := k
      let built := origin release
      have opened : built.openFiles = ctx.kernel.openFiles := (congrArg KernelData.openFiles same).trans kept.1
      have vms : built.drivers.kvm = ctx.kernel.drivers.kvm := (congrArg (fun k : KernelData => k.drivers.kvm) same).trans kept.2.1
      have sockets : built.sockets = ctx.kernel.sockets := (congrArg KernelData.sockets same).trans kept.2.2
      have clean : VM.NoKvm built := ⟨fun id f got => h.noKvm.files id f (opened ▸ got),vms ▸ h.noKvm.vms⟩
      exact opened ▸ offsets_after_departure (k := built) clean
        (fun id sock got => net id sock (by simpa only [KernelData.socket?,sockets] using got)) release

end ProvableZdr.Gate.Proof.Extra.ChildTrack
