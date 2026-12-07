import ProvableZdr.Gate.Proof.Sub.KfSigkill.ConfigFdSocketExit
import ProvableZdr.Gate.Proof.Machine.ProcessExec
import ProvableZdr.Gate.Proof.Files.FatalStep

/-! Socket-row projection of the loader walk in `Pid1SocketFiles.Pinned.complete`.
Before image installation the loader edits task and memory state. The only deletion
of a socket follows the final release of the old task's file-table references. -/
namespace ProvableZdr.Gate.Proof.KfSigkill.ConfigFd.SocketExec
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUser.Syscalls LinuxUserProofs Procs Walk Execs

private theorem fatal {ctx last : Context} {file out} (ready : Files.DeliveryReady ctx.kernel)
    (ran : ((privconst% LinuxUser.Syscalls.Execve LinuxUser.Syscalls.Execve.fatal) file).run ctx =
      .ok (out,last)) : last.kernel.sockets = ctx.kernel.sockets := by
  revert ran
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Execve `LinuxUser.Syscalls.Execve.fatal))))
  intro ran
  obtain ⟨task, _, got, ran⟩ := run_bind_ok ran
  rw [(run_getCurrentTask got).1] at ran
  obtain ⟨_, _, logged, ran⟩ := run_bind_ok ran
  cases logged
  obtain ⟨_, _, cleared, ran⟩ := run_bind_ok ran
  cases cleared
  let k := ctx.kernel.clearUnkillable task.process
  have tables : k.sockets = ctx.kernel.sockets ∧ k.tasks = ctx.kernel.tasks ∧ k.hostFacts = ctx.kernel.hostFacts := by
    unfold k KernelData.clearUnkillable
    split <;> exact ⟨rfl,rfl,rfl⟩
  have init : ∃ t, k.task? pid1 = some t ∧ t.process = .namespaceInit := by
    simpa only [KernelData.task?, tables.2.1] using (Option.map_eq_some_iff.mp ready.init)
  have after := Files.fatal_with_init (pid := task.process) (tables.2.2 ▸ ready.root) init ran
  exact after.sockets.trans tables.1

set_option maxHeartbeats 3200000 in
theorem complete {ctx last : Context} {tid task entry child work out}
    (h : HandlerState child ctx.kernel) (net : OnlyVsockSockets ctx.kernel)
    (current : ctx.kernel.current = some tid) (found : ctx.kernel.task? tid = some task)
    (ph : task.phase = .syscall entry) (off : tid ≠ pid1)
    (ran : (Execve.complete work).run ctx = .ok (out,last)) : Files.SocketSurvivors ctx.kernel last.kernel := by
  have leader := congrArg ProcessId.leaderTid (h.facts.leaders tid task found)
  change task.process.leaderTid = tid at leader
  unfold Execve.complete at ran
  obtain ⟨caller, c1, gotCurrent, ran⟩ := run_bind_ok ran
  obtain ⟨eq1, selected⟩ := run_getCurrent gotCurrent
  rw [eq1] at ran
  clear eq1 gotCurrent c1
  obtain rfl : tid = caller := Option.some.inj (current.symm.trans selected)
  obtain ⟨running, c2, gotTask, ran⟩ := run_bind_ok ran
  obtain ⟨eq2, cur⟩ := run_getCurrentTask gotTask
  rw [eq2] at ran
  clear eq2 gotTask c2
  obtain rfl : task = running := by simpa [KernelData.currentTask?, current, found] using cur
  have ran := Transfers.run_get_bind ran
  try dsimp only at ran
  have ran := Walk.run_unless ran
  simp only [leader, beq_self_eq_true, ite_true] at ran
  obtain ⟨_, c3, set, ran⟩ := run_bind_ok ran
  obtain ⟨v4, c4, cleaned, ran⟩ := run_bind_ok ran
  have cleaned' : (Exit.cleanup tid task (Exit.mmShared c3.kernel tid task)).run c3 = .ok ((),c4) := by
    cases set; exact cleaned
  have cleanup {c : Context} (before : HandlerState child c.kernel)
      (atTid : c.kernel.task? tid = some {task with threadOrder := 0})
      (selected : c.kernel.current = some tid)
      (run : (Exit.cleanup tid task (Exit.mmShared c.kernel tid task)).run c = .ok ((),c4)) :
      HandlerState child c4.kernel ∧ c4.kernel.current = some tid ∧
        c4.kernel.task? tid = some {task with threadOrder := 0} := by
    have frame := MemoryFrame.exitCleanup before.facts.waits run
    refine ⟨before.memory frame, ?_⟩
    have carry {u : KernelData} (fr : MemoryFrame c.kernel u) : u.current = some tid ∧
        u.task? tid = some {task with threadOrder := 0} := by cases fr; exact ⟨selected, atTid⟩
    exact carry frame
  have start : HandlerState child c3.kernel ∧ c3.kernel.task? tid = some {task with threadOrder := 0} := by
    cases set
    apply ExecCall.beforeCleanup h off found ph <;> rfl
  have sel3 : c3.kernel.current = some tid := by cases set; rfl
  obtain ⟨h4,cur4,row4⟩ := cleanup start.1 start.2 sel3 cleaned'
  obtain ⟨_, c5, modded, ran⟩ := run_bind_ok ran
  obtain ⟨tid', task4, sel4, hit4, eq5⟩ := run_modifyCurrentTask modded
  obtain rfl : tid' = tid := Option.some.inj (sel4.symm.trans cur4)
  obtain rfl : task4 = {task with threadOrder := 0} := Option.some.inj (hit4.symm.trans row4)
  let clean := Rseq.clear {{task with threadOrder := 0} with robustHead := 0, clearChildTid := 0}
  have regs := row_rseq h4.facts.tasks hit4
  have h5 : HandlerState child c5.kernel := by
    rw [eq5]
    exact h4.setTask hit4 clean (by simp only [rowView, clean, Rseq.clear, regs.1, regs.2]; rfl) rfl rfl

  have same : c5.kernel.sockets = ctx.kernel.sockets := by
    rw [eq5]
    have memory {u : KernelData} (fr : MemoryFrame c3.kernel u) : u.sockets = c3.kernel.sockets := by
      cases fr; rfl
    have eq := memory (MemoryFrame.exitCleanup start.1.facts.waits cleaned')
    cases set
    exact eq
  have dies {c : Context} {file} (rdy : Files.DeliveryReady c.kernel) (sockets : c.kernel.sockets = ctx.kernel.sockets)
      (run : ((privconst% LinuxUser.Syscalls.Execve LinuxUser.Syscalls.Execve.fatal) file).run c = .ok (out,last)) :
      Files.SocketSurvivors ctx.kernel last.kernel := by
    have eq := (fatal rdy run).trans sockets
    intro id sock hit
    simpa only [KernelData.socket?, eq] using hit
  cases work with
  | killed file _ => exact dies h5.ready same ran
  | install file executable input choice layout limit interpreter =>
    dsimp only at ran
    obtain ⟨failed,c6,asked,ran⟩ := run_bind_ok ran
    have six := reads_allocationFailed _ asked
    cases failed with
    | true => exact dies (six ▸ h5.ready) ((congrArg KernelData.sockets six).trans same) ran
    | false =>
      simp only [Bool.false_eq_true,ite_false] at ran
      have ran := Transfers.run_get_bind ran
      obtain ⟨_,c7,table,ran⟩ := run_bind_ok ran
      rw [(Transfers.run_getFileTable table).1] at ran
      obtain ⟨_,_,_,ran⟩ := run_bind_ok ran
      obtain ⟨_,_,_,ran⟩ := run_bind_ok ran
      obtain ⟨u_,_,lifted_,ran⟩ := run_bind_ok ran
      have release := KernelData.releaseDepartedE_of_ok (run_liftM_gap_ok lifted_).1
      obtain ⟨_,_',setRun_,tail_⟩ := run_bind_ok ran
      rw [setReleased_run] at setRun_
      cases setRun_
      cases tail_
      let origin {k : KernelData} {t : Task} {u events} (_ : k.releaseDepartedE [t] = .ok (u,events)) := k
      let built := origin release

      have tables : built.sockets = ctx.kernel.sockets := (congrArg KernelData.sockets six).trans same
      have net' : OnlyVsockSockets built := by simpa only [OnlyVsockSockets, KernelData.socket?, tables] using net
      have kept := SocketExit.departure net' release
      intro id sock present
      simpa only [KernelData.socket?, tables] using (show built.socket? id = some sock from kept id sock present)

end ProvableZdr.Gate.Proof.KfSigkill.ConfigFd.SocketExec
