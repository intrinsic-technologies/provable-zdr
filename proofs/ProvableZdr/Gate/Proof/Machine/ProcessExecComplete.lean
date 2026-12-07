import ProvableZdr.Gate.Proof.Machine.KernelFrame.ExecTable
import ProvableZdr.Gate.Proof.Machine.ProcessExecImage
import ProvableZdr.Gate.Proof.Machine.ProcessDeparted
import ProvableZdr.Gate.Proof.Machine.ProcessExitMemory

namespace ProvableZdr.Gate.Proof.Procs.ExecCall
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUser.Syscalls LinuxUserProofs Walk Execs

inductive Result (child : Option Tid) : Outcome → KernelData → Prop where
  | returns {k} (v) : HandlerState child k → Result child (.returns v) k
  | exits {k} : Facts k child → Result child .exits k
  | executes {k} (ip sp) : HandlerState child k → Result child (.executes ip sp) k

private theorem fatal {ctx last : Context} {file out tid caller child}
    (h : HandlerState child ctx.kernel) (current : ctx.kernel.current = some tid)
    (found : ctx.kernel.task? tid = some caller) (off : tid ≠ pid1)
    (ran : ((privconst% LinuxUser.Syscalls.Execve LinuxUser.Syscalls.Execve.fatal) file).run ctx =
      .ok (out,last)) : Result child out last.kernel ∧ out = .exits ∧ last.kernel.fileTables = ctx.kernel.fileTables ∧
      last.kernel.openFiles = ctx.kernel.openFiles := by
  revert ran
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Execve `LinuxUser.Syscalls.Execve.fatal))))
  intro ran
  obtain ⟨running, c1, gotTask, ran⟩ := run_bind_ok ran
  obtain ⟨eq1, isCurrent⟩ := run_getCurrentTask gotTask
  rw [eq1] at ran
  obtain rfl : caller = running := by simpa [KernelData.currentTask?, current, found] using isCurrent
  obtain ⟨_, c2, logged, ran⟩ := run_bind_ok ran
  cases logged
  obtain ⟨_, c3, cleared, ran⟩ := run_bind_ok ran
  cases cleared
  have diff : caller.process ≠ .namespaceInit := fun eq => off (congrArg ProcessId.leaderTid
    ((h.facts.leaders tid caller found).symm.trans eq))
  have clear : ctx.kernel.clearUnkillable caller.process = ctx.kernel := by simp [KernelData.clearUnkillable, diff]
  have body {c : Context} (same : c.kernel = ctx.kernel)
      (run : (Exit.fatal caller.process (.killed Signal.SIGSEGV true)).run c = .ok (out,last)) :
      Result child out last.kernel ∧ out = .exits ∧ last.kernel.fileTables = ctx.kernel.fileTables ∧
      last.kernel.openFiles = ctx.kernel.openFiles := by
    obtain ⟨p,group⟩ := row_process h.facts.tasks found
    obtain ⟨parent,parentAt,root⟩ := Option.map_eq_some_iff.mp h.ready.init
    have peer := fatal_has_peer parentAt root diff
    have allow : caller.process.requireNotGlobalInit c.kernel.hostFacts.nestedPidNamespace = .ok () := by
      simp [ProcessId.requireNotGlobalInit, diff]
    rw [fatal_run_with_peer _ (same ▸ group) (same ▸ peer) allow] at run
    cases run
    refine ⟨.exits ?_, rfl, ?_, ?_⟩
    all_goals rw [same]
    rotate_left
    · exact (ScheduleRows.group_exit ..).tables
    · exact (ScheduleRows.group_exit ..).opened
    apply Facts.groupExitFromIdle h.facts.idle
    · intro x mem
      obtain ⟨listed,_⟩ := List.mem_filter.mp (List.mem_mergeSort.mp mem)
      have hit : ctx.kernel.task? x.1 = some x.2 := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp listed
      exact ⟨hit, h.facts.noExec_of_empty h.empty hit⟩
    · exact fun _ _ hit _ => h.facts.noExec_of_empty h.empty hit
  exact body clear ran

private theorem group_read {c l : Context} {p : Process} (ran : getProcess.run c = .ok (p,l)) :
    c.kernel.currentProcess? = some p := by
  unfold getProcess at ran
  have ran := Transfers.run_get_bind ran
  split at ran
  · cases ran; assumption
  · contradiction

/-- The measured child was running an exec syscall at the loader failure that staged this kernel. -/
inductive LoaderFailure (child : Option Tid) (tid : Tid) : KernelData → Prop where
  | fatal {c l : Context} {t : Task} {e : SyscallEntry} {file : FileId} {v : Outcome} :
    HandlerState child c.kernel → c.kernel.current = some tid → c.kernel.task? tid = some t →
    t.phase = .syscall e → tid ≠ pid1 →
    ((privconst% LinuxUser.Syscalls.Execve LinuxUser.Syscalls.Execve.fatal) file).run c = .ok (v,l) →
    LoaderFailure child tid l.kernel

set_option maxHeartbeats 3200000 in
/-- The commit point keeps the process invariants across cleanup, a loader death, or
installation and release of the old image. -/
theorem complete_with_failure {ctx last : Context} {tid task entry child work out}
    (h : HandlerState child ctx.kernel) (net : OnlyVsockSockets ctx.kernel)
    (current : ctx.kernel.current = some tid) (found : ctx.kernel.task? tid = some task)
    (ph : task.phase = .syscall entry) (off : tid ≠ pid1)
    (ran : (Execve.complete work).run ctx = .ok (out,last)) :
    Result child out last.kernel ∧ KernelFrame.ExecDispatch ctx.kernel tid task.fileTable out last.kernel ∧
      (out = .exits → LoaderFailure child tid last.kernel) := by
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
  have sourceTables : c5.kernel.fileTables = ctx.kernel.fileTables ∧ c5.kernel.openFiles = ctx.kernel.openFiles := by
    rw [eq5]
    have frame := MemoryFrame.exitCleanup start.1.facts.waits cleaned'
    have same {k u} (fr : MemoryFrame k u) : u.fileTables = k.fileTables ∧ u.openFiles = k.openFiles := by
      cases fr; exact ⟨rfl, rfl⟩
    obtain ⟨tabs, files⟩ := same frame
    cases set
    exact ⟨tabs, files⟩
  have died {g : KernelData} (same : g = c5.kernel) (h : Result child out last.kernel ∧ out = .exits ∧
      last.kernel.fileTables = g.fileTables ∧ last.kernel.openFiles = g.openFiles) :
      Result child out last.kernel ∧ KernelFrame.ExecDispatch ctx.kernel tid' task.fileTable out last.kernel :=
    ⟨h.1, fun _ _ ok => by rw [h.2.1] at ok; contradiction, fun _ ok => by rw [h.2.1] at ok; contradiction,
      fun b => b.same (h.2.2.1.trans (same ▸ sourceTables.1)) (h.2.2.2.trans (same ▸ sourceTables.2))⟩
  cases work with
  | killed file _ =>
    have result := died rfl (fatal h5 sel5 row5 off ran)
    exact ⟨result.1,result.2,fun _ => .fatal (t := clean) h5 sel5 row5 ph off ran⟩
  | install file executable input choice layout stackLimit interpreter =>
    dsimp only at ran
    obtain ⟨failed,c6,asked,ran⟩ := run_bind_ok ran
    have same6 := reads_allocationFailed _ asked
    cases failed with
    | true =>
      simp only [ite_true] at ran
      have result := died same6 (fatal (same6 ▸ h5) (same6 ▸ sel5) (same6 ▸ row5) off ran)
      exact ⟨result.1,result.2,fun _ => .fatal (t := clean) (same6 ▸ h5) (same6 ▸ sel5) (same6 ▸ row5) ph off ran⟩
    | false =>
      simp only [Bool.false_eq_true, ite_false] at ran
      have ran := Transfers.run_get_bind ran
      obtain ⟨files,c7,gotTable,ran⟩ := run_bind_ok ran
      rw [(Transfers.run_getFileTable gotTable).1] at ran
      obtain ⟨proc,c8,gotProc,ran⟩ := run_bind_ok ran
      have same8 := reads_getProcess gotProc
      obtain ⟨cur9,c9,gotCur,ran⟩ := run_bind_ok ran
      have at9 := (run_getCurrentTask gotCur).2
      obtain ⟨u,c10,lifted,ran⟩ := run_bind_ok ran
      have released := KernelData.releaseDepartedE_of_ok (run_liftM_gap_ok lifted).1
      obtain ⟨_,c11,setRun,tail⟩ := run_bind_ok ran
      rw [setReleased_run] at setRun
      cases setRun
      cases tail
      have row6 : c6.kernel.task? tid' = some clean := same6 ▸ row5
      have sel6 : c6.kernel.current = some tid' := same6 ▸ sel5
      rw [same8] at at9
      simp only [KernelData.currentTask?,sel6,Option.bind_some,row6,Option.some.injEq] at at9
      subst cur9
      have was := group_read gotProc
      simp only [KernelData.currentProcess?,KernelData.currentTask?,sel6,Option.bind_some,row6] at was
      let sourceOfRelease {k : KernelData} {t : Task} {u events}
          (_ : k.releaseDepartedE [t] = .ok (u, events)) := k
      let built := sourceOfRelease released
      have hBuilt : HandlerState child built := by
        unfold built sourceOfRelease
        exact installed (same6 ▸ h5) off row6 ph was sel6 rfl rfl
          ⟨⟨rfl,rfl,id,id⟩,rfl,rfl⟩ rfl rfl rfl rfl rfl (Files.after_exec_actions {} _)
          _ _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      have tab := (Transfers.run_getFileTable gotTable).2
      simp only [KernelData.currentFileTable?, KernelData.currentTask?, sel6, Option.bind_some, row6] at tab
      refine ⟨.executes _ _ (Departed.release hBuilt (fun id sock hit => net5 id sock (same6 ▸ hit)) released),
        ⟨?_, fun _ => nofun, ?_⟩, nofun⟩
      case refine_2 =>
        intro backed
        apply KernelFrame.exec_backed_release (k := c6.kernel) (built := built) (u := u)
          (backed.same (same6 ▸ sourceTables.1) (same6 ▸ sourceTables.2)) tab rfl _ rfl
          hBuilt.noKvm (fun id sock hit => net5 id sock (same6 ▸ hit)) released
        change (if _ then files.copy else files).closeOnExec.descriptors = files.closeOnExec.descriptors
        split <;> rfl
      apply KernelFrame.ExecEffect.source (m := c6.kernel) _ (same6 ▸ sourceTables.1) (same6 ▸ sourceTables.2)
      intro ip sp _
      apply KernelFrame.exec_table_release (k := c6.kernel) tab (by rfl) (by rfl) (by rfl) _ (by rfl)
        hBuilt.noKvm (fun id sock hit => net5 id sock (same6 ▸ hit)) released
      change (if _ then files.copy else files).closeOnExec.descriptors = files.closeOnExec.descriptors
      split <;> rfl

theorem complete_descriptor_result {ctx last : Context} {tid task entry child work out}
    (h : HandlerState child ctx.kernel) (net : OnlyVsockSockets ctx.kernel)
    (current : ctx.kernel.current = some tid) (found : ctx.kernel.task? tid = some task)
    (ph : task.phase = .syscall entry) (off : tid ≠ pid1)
    (ran : (Execve.complete work).run ctx = .ok (out,last)) :
    Result child out last.kernel ∧ KernelFrame.ExecDispatch ctx.kernel tid task.fileTable out last.kernel := by
  obtain ⟨result,effect,_⟩ := complete_with_failure h net current found ph off ran
  exact ⟨result,effect⟩

theorem complete_tables {ctx last : Context} {tid task entry child work out}
    (h : HandlerState child ctx.kernel) (net : OnlyVsockSockets ctx.kernel)
    (current : ctx.kernel.current = some tid) (found : ctx.kernel.task? tid = some task)
    (ph : task.phase = .syscall entry) (off : tid ≠ pid1)
    (ran : (Execve.complete work).run ctx = .ok (out,last)) :
    Result child out last.kernel ∧ KernelFrame.ExecEffect ctx.kernel tid task.fileTable out last.kernel := by
  obtain ⟨result, descriptor⟩ := complete_descriptor_result h net current found ph off ran
  exact ⟨result, descriptor.installed⟩

theorem complete {ctx last : Context} {tid task entry child work out}
    (h : HandlerState child ctx.kernel) (net : OnlyVsockSockets ctx.kernel)
    (current : ctx.kernel.current = some tid) (found : ctx.kernel.task? tid = some task)
    (ph : task.phase = .syscall entry) (off : tid ≠ pid1)
    (ran : (Execve.complete work).run ctx = .ok (out,last)) : Result child out last.kernel :=
  (complete_tables h net current found ph off ran).1

end ProvableZdr.Gate.Proof.Procs.ExecCall
