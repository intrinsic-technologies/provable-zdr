import ProvableZdr.Gate.Proof.Machine.Extra.Pid1SocketTable
import ProvableZdr.Gate.Proof.Machine.ProcessExec

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.Pid1SocketFiles.Pinned
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls Procs Walk Execs
variable {id : FileTableId} {tbl : FileTable}

theorem replace {k u : KernelData} {tid : Tid} {t : Task} (h : Pinned id tbl k) (off : tid ≠ pid1)
    (own : t.fileTable ≠ id) (rows : ∀ n, u.task? n = if tid = n then some t else k.task? n)
    (tab : u.fileTable? id = k.fileTable? id) : Pinned id tbl u := by
  refine ⟨by rw [rows,ite_eq_right off]; exact h.1,tab.trans h.2.1,?_⟩
  intro key new child found
  rw [rows] at found
  split at found
  · cases found; exact own
  · exact h.2.2 key new child found

private theorem fatal {ctx last : Context} {file out tid t child}
    (h : HandlerState child ctx.kernel) (pin : Pinned id tbl ctx.kernel)
    (cur : ctx.kernel.current = some tid) (hit : ctx.kernel.task? tid = some t) (off : tid ≠ pid1)
    (ran : ((privconst% LinuxUser.Syscalls.Execve LinuxUser.Syscalls.Execve.fatal) file).run ctx = .ok (out,last)) :
    Pinned id tbl last.kernel := by
  obtain ⟨init,root,eq⟩ := Option.map_eq_some_iff.mp pin.1
  have diff : init.process ≠ t.process := fun he => off (congrArg ProcessId.leaderTid
    ((h.facts.leaders _ _ hit).symm.trans (he.symm.trans (h.facts.leaders _ _ root))))
  have dep := (Execs.fatal_run cur hit root diff ran).1
  have tabs := ((privconst% ProvableZdr.Gate.Proof.Machine.ProcessExecComplete
    ProvableZdr.Gate.Proof.Procs.ExecCall.fatal) h cur hit off ran).2.2.1
  obtain ⟨next,now,_,same,_⟩ := dep.init init root
  apply pin.of_rows _ _ (by simp only [KernelData.fileTable?,tabs])
  · simp only [now,root,Option.map_some,same]
  · intro key t' _ was
    obtain ⟨old,row,_,table,_⟩ := dep.tasks key t' was
    exact ⟨old,row,table⟩

open scoped LinuxUserProofs.VM.FileTableOrder in
private theorem fresh {k b : KernelData} {tid : Tid} {t : Task} {ft : FileTable}
    (h : Pinned id tbl k) (off : tid ≠ pid1)
    (tasks : b.tasks = k.tasks.insert tid t) (tables : b.fileTables = k.fileTables.insert t.fileTable ft)
    (above : t.fileTable.val = 1 + k.fileTables.foldl (fun n x _ => max n x.val) 0) : Pinned id tbl b := by
  have apart : t.fileTable ≠ id := by
    intro eq
    have bound := Execs.table_below_fold k id tbl h.2.1
    rw [eq] at above
    omega
  apply h.replace off apart
  · intro n
    simp only [KernelData.task?,tasks,Std.TreeMap.get?_eq_getElem?,Std.TreeMap.getElem?_insert,tid_compare_eq]
  · simp only [KernelData.fileTable?,tables,Std.TreeMap.get?_eq_getElem?,Std.TreeMap.getElem?_insert,
      ite_eq_right (fun e => apart (Std.LawfulEqCmp.eq_of_compare e))]

set_option maxHeartbeats 3200000 in
/-- Across exec's irreversible commit, the old child table may be released,
while allocation of the new child table leaves init's existing table intact. -/
theorem complete {ctx last : Context} {tid task entry child work out}
    (h : HandlerState child ctx.kernel) (net : OnlyVsockSockets ctx.kernel) (pin : Pinned id tbl ctx.kernel)
    (current : ctx.kernel.current = some tid) (found : ctx.kernel.task? tid = some task)
    (ph : task.phase = .syscall entry) (off : tid ≠ pid1)
    (ran : (Execve.complete work).run ctx = .ok (out,last)) : Pinned id tbl last.kernel := by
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
  have net3 : OnlyVsockSockets c3.kernel := by cases set; exact fun id sock hit => net id sock hit
  have net4 : OnlyVsockSockets c4.kernel := Files.exit_cleanup_protocols _ _ _ net3 cleaned'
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
  have net5 : OnlyVsockSockets c5.kernel := by rw [eq5]; exact fun id sock hit => net4 id sock hit
  have own : task.fileTable ≠ id := pin.2.2 tid' task off found
  have replace3 {g : KernelData} (rows : g.tasks = (ctx.kernel.tasks.erase tid').insert tid' {task with threadOrder := 0})
      (tables : g.fileTables = ctx.kernel.fileTables) : Pinned id tbl g := by
    apply pin.replace (u := g) off (t := {task with threadOrder := 0}) own _ (by simp only [KernelData.fileTable?,tables])
    intro n
    simp only [KernelData.task?,rows,Std.TreeMap.get?_eq_getElem?,Std.TreeMap.getElem?_insert,
      Std.TreeMap.getElem?_erase,tid_compare_eq]
    split <;> rfl
  have pin3 : Pinned id tbl c3.kernel := by cases set; exact replace3 rfl rfl
  have memory {g : KernelData} (fr : MemoryFrame c3.kernel g) : Pinned id tbl g := by
    cases fr
    exact pin3
  have pin4 := memory (MemoryFrame.exitCleanup start.1.facts.waits cleaned')
  have pin5 : Pinned id tbl c5.kernel := by
    rw [eq5]
    exact pin4.replace (u := c4.kernel.setTask tid' clean) off (t := clean) own
      (fun n => task?_setTask c4.kernel tid' n clean) rfl
  cases work with
  | killed file _ => exact fatal h5 pin5 sel5 row5 off ran
  | install file executable input choice layout stackLimit interpreter =>
    dsimp only at ran
    obtain ⟨failed,c6,asked,ran⟩ := run_bind_ok ran
    have same6 := reads_allocationFailed _ asked
    cases failed with
    | true =>
      simp only [ite_true] at ran
      exact fatal (same6 ▸ h5) (same6 ▸ pin5) (same6 ▸ sel5) (same6 ▸ row5) off ran
    | false =>
      simp only [Bool.false_eq_true, ite_false] at ran
      have ran := Transfers.run_get_bind ran
      obtain ⟨files,c7,gotTable,ran⟩ := run_bind_ok ran
      rw [(Transfers.run_getFileTable gotTable).1] at ran
      obtain ⟨proc,c8,gotProc,ran⟩ := run_bind_ok ran
      have same8 := reads_getProcess gotProc
      obtain ⟨cur9,c9,gotCur,ran⟩ := run_bind_ok ran
      have at9 := (run_getCurrentTask gotCur).2
      obtain ⟨uc10,c10,liftedc10,ran⟩ := run_bind_ok ran
      have released := KernelData.releaseDepartedE_of_ok (run_liftM_gap_ok liftedc10).1
      obtain ⟨_,c10',setRunc10,tailc10⟩ := run_bind_ok ran
      rw [setReleased_run] at setRunc10
      cases setRunc10
      cases tailc10
      have row6 : c6.kernel.task? tid' = some clean := same6 ▸ row5
      have sel6 : c6.kernel.current = some tid' := same6 ▸ sel5
      rw [same8] at at9
      simp only [KernelData.currentTask?,sel6,Option.bind_some,row6,Option.some.injEq] at at9
      subst cur9
      let sourceOfRelease {k : KernelData} {t : Task} {u events}
          (_ : k.releaseDepartedE [t] = .ok (u, events)) := k
      let built := sourceOfRelease released
      have pre : Pinned id tbl c6.kernel := same6 ▸ pin5
      have installed : Pinned id tbl built := fresh pre off rfl rfl rfl
      have clean6 : VM.NoKvm c6.kernel := same6 ▸ h5.noKvm
      have free : VM.NoKvm built := ⟨clean6.files,clean6.vms⟩
      exact installed.release own free (fun sid sock hit => net5 sid sock (same6 ▸ hit)) released

end ProvableZdr.Gate.Proof.Extra.KernelStop.Pid1SocketFiles.Pinned
