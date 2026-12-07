import ProvableZdr.Gate.Proof.Sub.ParkedPid1.ParkedSocketRelease

namespace ProvableZdr.Gate.Proof.Sub.ParkedPid1.ParkedSocket
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUser.Syscalls LinuxUserProofs Procs Walk Execs KernelFrame Extra.KernelStop

/- Loader failure changes no socket row. An installed image releases the old child table
from a state with the same open descriptions, pipes, sockets and KVM data as the source. -/
set_option maxHeartbeats 3200000 in
private theorem complete {ctx last : Context} {tid task entry child work out}
    (h : HandlerState child ctx.kernel) (valid : ReleaseTables ctx.kernel)
    (current : ctx.kernel.current = some tid) (found : ctx.kernel.task? tid = some task)
    (ph : task.phase = .syscall entry) (off : tid ≠ pid1)
    (ran : (Execve.complete work).run ctx = .ok (out,last)) : ReleaseResult ctx.kernel last.kernel := by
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

  have valid3 : ReleaseTables c3.kernel := by cases set; exact valid.frame rfl rfl rfl rfl
  have memory {u : KernelData} (fr : MemoryFrame c3.kernel u) : ReleaseTables u ∧ u.sockets = ctx.kernel.sockets := by
    cases fr
    exact ⟨valid3.frame rfl rfl rfl rfl,by cases set; rfl⟩
  obtain ⟨valid4,same4⟩ := memory (MemoryFrame.exitCleanup start.1.facts.waits cleaned')
  have valid5 : ReleaseTables c5.kernel := by rw [eq5]; exact valid4.frame rfl rfl rfl rfl
  have same : c5.kernel.sockets = ctx.kernel.sockets := by rw [eq5]; exact same4
  have dies {c : Context} {file} (rdy : Files.DeliveryReady c.kernel) (sockets : c.kernel.sockets = ctx.kernel.sockets)
      (run : ((privconst% LinuxUser.Syscalls.Execve LinuxUser.Syscalls.Execve.fatal) file).run c = .ok (out,last)) :
      ReleaseResult ctx.kernel last.kernel :=
    .inl (((privconst% ProvableZdr.Gate.Proof.Sub.KfSigkill.ConfigFdSocketExecImage
      ProvableZdr.Gate.Proof.KfSigkill.ConfigFd.SocketExec.fatal) rdy run).trans sockets)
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

      have valid6 : ReleaseTables c6.kernel := six ▸ valid5
      have tables : ReleaseTables built := valid6.frame rfl rfl rfl rfl
      exact .inr (backed_of_files (release_departed_files tables release).tables.files)

set_option maxHeartbeats 3200000 in
private theorem execute {k : KernelData} {tid task raw entry child}
    (h : HandlerState child k) (valid : ReleaseTables k)
    (current : k.current = some tid) (found : k.task? tid = some task)
    (phase : task.phase = .syscall entry) (off : tid ≠ pid1) :
    Outcomes (fun g => g = k) (fun _ g => ReleaseResult k g) (Execve.execute raw) := by
  let cleared := k.setTask tid (LinuxLemmas.Execve.limitCleared task)
  let refreshed := k.setTask tid (Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared task))
  have h1 : HandlerState child refreshed := h.setTask found _ (by
    obtain ⟨_,flag⟩ := row_rseq h.facts.tasks found
    change rowView (Rseq.scheduleRefresh task) = _
    unfold rowView Rseq.scheduleRefresh
    simp only [flag]; cases task.rseq <;> rfl) rfl rfl

  have h1L : HandlerState child cleared := h.setTask found _ rfl rfl rfl
  have ret0 : ∀ g, g = k → ReleaseResult k g := fun _ eq => eq ▸ .inl rfl
  have ret1 : ∀ g, g = refreshed → ReleaseResult k g := by rintro _ rfl; exact .inl rfl
  have retL : ∀ g, g = cleared → ReleaseResult k g := by rintro _ rfl; exact .inl rfl
  have task0 : ∀ g, g = k → g.currentTask? = some task := by
    rintro g rfl; simp [KernelData.currentTask?,current,found]
  have current1 : ∀ g, g = refreshed → g.current = some tid := by rintro g rfl; exact current
  have leaf (work : PendingExec) : Outcomes (fun g => g = refreshed) (fun _ g => ReleaseResult k g)
      (Execve.complete work) := by
    intro ctx last out same run
    have row : refreshed.task? tid = some (Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared task)) := by simp only [refreshed,task?_setTask,ite_true]
    have rows := complete (task := Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared task)) (same ▸ h1)
      (same ▸ (valid.frame (u := refreshed) rfl rfl rfl rfl))
      (current1 _ same) (same ▸ row) phase off run
    exact rows.rebase (show ctx.kernel.sockets = k.sockets by rw [same]; rfl)
  have peersEmpty : ((k.threadsInOrder task.process).filter (fun x => x.1 != tid)).isEmpty = true := by
    rw [ExitGroupCall.members h.facts.leaders found]; simp
  intro ctx last out start ran
  exact Outcomes.execute (T := fun _ g => ReleaseResult k g) (raw := raw) current found peersEmpty
    (fun _ => ret0) (fun _ _ => retL) (fun _ => ret1) leaf start ran

theorem execTables {h s tid answers r} (src : SourceFacts h s)
    (call : KernelData.PendingSyscall s.external tid) (child : tid ≠ pid1)
    (nr : Engine.syscallNumber call.entry.context = 59)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) :
    ReleaseResult s.external r.kernel := by
  obtain ⟨childId,facts⟩ := src.machine.procs
  obtain ⟨cur,found,ph⟩ := pendingSyscall_lookup call
  rw [nr] at ran
  apply dispatchRelease (op := fun a => growingStacks (Execve.execute a)) rfl _ ran
  intro last out body
  apply stack_retries (Q := fun _ k => ReleaseResult s.external k) _ body
  intro c l o growth one
  have active := growth.induct_state (ExitGroupCall.Active.of_machine src.machine facts) (fun _ _ _ _ _ _ h => h.grow ..)
  have q := growth.quiet
  have rows := execute active.handler (releaseGrowth growth (releaseSource src)) (q.current.trans cur)
    (by simpa only [KernelData.task?,q.tasks] using found) ph child rfl one
  exact rows.rebase ((privconst% ProvableZdr.Gate.Proof.Sub.KfSigkill.ConfigFdPeerReply
    ProvableZdr.Gate.Proof.KfSigkill.ConfigFd.grew_sockets) growth)

end ProvableZdr.Gate.Proof.Sub.ParkedPid1.ParkedSocket
