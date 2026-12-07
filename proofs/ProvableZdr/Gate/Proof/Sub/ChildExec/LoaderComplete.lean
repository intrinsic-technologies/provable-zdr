import ProvableZdr.Gate.Proof.Sub.KfSigkill.FatalExec
import ProvableZdr.Gate.Proof.Sub.ExecIsolation.ExecComplete

namespace ProvableZdr.Gate.Proof.Sub.ChildExec.Loader
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open Walk Execs Procs Procs.ExecCall KfSigkill KfSigkill.EvExec

/-- Every loader-death event names the file being executed. -/
def FilesAt (file : FileId) (events : List Event) : Prop :=
  ∀ pid inode, Event.execLoaderDeath pid inode ∈ events → inode = file

def workFile : PendingExec → FileId
  | .killed file _ | .install file .. => file

set_option maxHeartbeats 3200000 in
/-- The commit emits a loader-death event only on its two fatal branches. Both take
the inode in the pending work. This follows the cleanup in ExecIsolation.complete_values. The commit
never returns to the caller: it ends in a loader death (`.exits`) or the new program. -/
theorem complete_files {ctx last : Context} {tid task entry child work out}
    (h : HandlerState child ctx.kernel) (current : ctx.kernel.current = some tid)
    (found : ctx.kernel.task? tid = some task) (ph : task.phase = .syscall entry) (off : tid ≠ pid1)
    (ran : (Execve.complete work).run ctx = .ok (out,last)) :
    (∀ value, out ≠ .returns value) ∧
      (FilesAt (workFile work) ctx.events → FilesAt (workFile work) last.events) := by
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
    apply beforeCleanup h off found ph <;> rfl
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
  have sel5 : c5.kernel.current = some tid' := by rw [eq5]; exact sel4
  have row5 : c5.kernel.task? tid' = some clean := by rw [eq5,task?_setTask,ite_eq_left rfl]
  have ev5 : c5.events = ctx.events := by
    rw [keepModTask _ modded, EvCleanup.cleanup _ _ _ cleaned']
    cases set; rfl
  have fatalAt {c : Context} {file : FileId} (ready : Files.DeliveryReady c.kernel)
      (sel : c.kernel.current = some tid') (row : c.kernel.task? tid' = some clean)
      (run : ((privconst% LinuxUser.Syscalls.Execve LinuxUser.Syscalls.Execve.fatal) file).run c = .ok (out,last)) :
      (∀ value, out ≠ .returns value) ∧ (FilesAt file c.events → FilesAt file last.events) := by
    obtain ⟨_,_,exits,events,_⟩ := loader_fatal_run ready off sel row (h.facts.leaders _ task found) run
    refine ⟨fun value bad => (by rw [exits] at bad; cases bad), fun agrees => ?_⟩
    intro pid inode seen
    rw [events,List.mem_append] at seen
    rcases seen with before | hit
    · exact agrees _ _ before
    · cases List.mem_singleton.mp hit; rfl
  have before5 (old : FilesAt (workFile work) ctx.events) : FilesAt (workFile work) c5.events :=
    ev5 ▸ old
  cases work with
  | killed file _ =>
    exact (fatalAt h5.ready sel5 row5 ran).imp_right fun after old => after (before5 old)
  | install file executable input choice layout stackLimit interpreter =>
    dsimp only at ran
    obtain ⟨failed,c6,asked,ran⟩ := run_bind_ok ran
    have same6 := reads_allocationFailed _ asked
    have old6 (old : FilesAt file ctx.events) : FilesAt file c6.events := by
      rw [keepAllocationFailed _ asked]; exact before5 old
    cases failed with
    | true =>
      simp only [ite_true] at ran
      exact (fatalAt (same6 ▸ h5.ready) (same6 ▸ sel5) (same6 ▸ row5) ran).imp_right
        fun after old => after (old6 old)
    | false =>
      simp only [Bool.false_eq_true,ite_false] at ran
      have ran := Transfers.run_get_bind ran
      obtain ⟨files, c7, gotTable, ran⟩ := run_bind_ok ran
      obtain ⟨eq7, _⟩ := Transfers.run_getFileTable gotTable
      rw [eq7] at ran
      obtain ⟨proc, c8, gotProc, ran⟩ := run_bind_ok ran
      have ev8 := keepGetProcess gotProc
      obtain ⟨cur9, c9, gotCur, ran⟩ := run_bind_ok ran
      obtain ⟨eq9, _⟩ := run_getCurrentTask gotCur
      rw [eq9] at ran
      -- The release of the old resources (`liftM` of `releaseDeparted`, then `setReleased`)
      -- appends only vsock closes.
      obtain ⟨u, c10, lifted, rest⟩ := run_bind_ok ran
      obtain ⟨_, same10⟩ := run_liftM_gap_ok lifted
      subst same10
      obtain ⟨_, c11, setRun, tail⟩ := run_bind_ok rest
      rw [setReleased_run] at setRun
      cases setRun
      cases tail
      refine ⟨fun value bad => (by cases bad), fun old => ?_⟩
      intro pid inode seen
      have seen : Event.execLoaderDeath pid inode ∈
          c10.events ++ KernelData.releaseOutputs c10.kernel u := seen
      rw [List.mem_append] at seen
      rcases seen with before | output
      · exact old6 old pid inode (ev8 ▸ before)
      · obtain ⟨_, eq, _⟩ := KernelData.mem_releaseOutputs output
        cases eq

end ProvableZdr.Gate.Proof.Sub.ChildExec.Loader
