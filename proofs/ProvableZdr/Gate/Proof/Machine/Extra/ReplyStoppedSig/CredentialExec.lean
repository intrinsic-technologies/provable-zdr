import ProvableZdr.Gate.Proof.Machine.Extra.ReplyStoppedSig.CredentialWait
import ProvableZdr.Gate.Proof.Machine.Extra.ReplyStoppedSig.CredentialState
import ProvableZdr.Gate.Proof.Machine.ProcessExec
import ProvableZdr.Gate.Proof.Machine.KernelFrame.StackRetries

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases.CredentialLifetime
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open Procs KernelFrame Walk Execs Procs.ExecCall

open Sub.KfFields
private def Keeps (q : Tid) (k u : KernelData) := KnownAt q k → KnownAt q u
variable {q : Tid}
local notation "Pres" => Keeps q
private theorem compose {k m u} (a : Pres k m) (b : Pres m u) : Pres k u := fun h => b (a h)
private theorem memKeep {k m u} (old : Pres k m) (frame : MemoryFrame m u) : Pres k u := by
  cases frame
  exact old

private theorem fatal {ctx last : Context} {file out tid caller child}
    (h : HandlerState child ctx.kernel) (current : ctx.kernel.current = some tid)
    (found : ctx.kernel.task? tid = some caller) (off : tid ≠ pid1)
    (ran : ((privconst% LinuxUser.Syscalls.Execve LinuxUser.Syscalls.Execve.fatal) file).run ctx =
      .ok (out,last)) : Pres ctx.kernel last.kernel := by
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
      Pres ctx.kernel last.kernel := by
    obtain ⟨p,group⟩ := row_process h.facts.tasks found
    obtain ⟨parent,parentAt,root⟩ := Option.map_eq_some_iff.mp h.ready.init
    have peer := fatal_has_peer parentAt root diff
    have allow : caller.process.requireNotGlobalInit c.kernel.hostFacts.nestedPidNamespace = .ok () := by
      simp [ProcessId.requireNotGlobalInit, diff]
    rw [fatal_run_with_peer _ (same ▸ group) (same ▸ peer) allow] at run
    cases run
    rw [same]; exact transfer (Pid1Credentials.groupExit ..)
  exact body clear ran

private theorem complete {ctx last : Context} {tid task entry child work out}
    (h : HandlerState child ctx.kernel) (net : OnlyVsockSockets ctx.kernel)
    (current : ctx.kernel.current = some tid) (found : ctx.kernel.task? tid = some task)
    (ph : task.phase = .syscall entry) (off : tid ≠ pid1)
    (ran : (Execve.complete work).run ctx = .ok (out,last)) :
    Pres ctx.kernel last.kernel := by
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

  have rows3 (id : Tid) : c3.kernel.task? id = (ctx.kernel.setTask tid' {task with threadOrder := 0}).task? id := by
    cases set
    rw [task?_setTask]
    simp only [KernelData.task?,Std.TreeMap.get?_eq_getElem?,Std.TreeMap.getElem?_insert,
      Std.TreeMap.getElem?_erase,tid_compare_eq]
    split <;> rfl
  have exact3 : Pres ctx.kernel c3.kernel := by
    apply transfer
    unfold TaskCredentials
    rw [rows3]
    exact CredentialLifetime.set found rfl
  have exact4 : Pres ctx.kernel c4.kernel := memKeep exact3 (MemoryFrame.exitCleanup start.1.facts.waits cleaned')
  have exact5 : Pres ctx.kernel c5.kernel := by
    rw [eq5]
    exact compose exact4 (transfer (CredentialLifetime.set hit4 rfl))
  cases work with
  | killed file _ => exact compose exact5 (fatal h5 sel5 row5 off ran)
  | install file executable input choice layout stackLimit interpreter =>
    dsimp only at ran
    obtain ⟨failed,c6,asked,ran⟩ := run_bind_ok ran
    have same6 := reads_allocationFailed _ asked
    cases failed with
    | true =>
      simp only [ite_true] at ran
      exact compose exact5 (same6 ▸ fatal (same6 ▸ h5) (same6 ▸ sel5) (same6 ▸ row5) off ran)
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
      have was := (privconst% ProvableZdr.Gate.Proof.Machine.ProcessExecComplete ProvableZdr.Gate.Proof.Procs.ExecCall.group_read) gotProc
      simp only [KernelData.currentProcess?,KernelData.currentTask?,sel6,Option.bind_some,row6] at was
      let sourceOfRelease {k : KernelData} {t : Task} {u events}
          (_ : k.releaseDepartedE [t] = .ok (u, events)) := k
      let built := sourceOfRelease released
      have hBuilt : HandlerState child built := by
        unfold built sourceOfRelease
        exact ExecCall.installed (same6 ▸ h5) off row6 ph was sel6 rfl rfl
          ⟨⟨rfl,rfl,id,id⟩,rfl,rfl⟩ rfl rfl rfl rfl rfl (Files.after_exec_actions {} _)
          _ _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      have tasks := (Departed.release_frame hBuilt (fun id sock hit => net5 id sock (same6 ▸ hit)) released).2.2.1
      apply compose exact5
      apply compose (show Pres c5.kernel built from ?_) (transfer (of_tasks tasks))
      intro prev t hit
      change (c6.kernel.tasks.insert tid' _)[q]? = some t at hit
      rw [Std.TreeMap.getElem?_insert] at hit
      split at hit
      · cases hit
        constructor <;> rfl
      · rw [same6] at hit
        exact prev t hit

/-- Replacing a task's row keeps the tracked task's ids known when the new row's are known
whenever the old row's were (`execve` clears only the process-limit flag). -/
private theorem setKnown {k : KernelData} {tid : Tid} {old fresh : Task}
    (row : k.task? tid = some old) (known : KnownIds old.credentials → KnownIds fresh.credentials) :
    Pres k (k.setTask tid fresh) := by
  intro prior t hit
  rw [task?_setTask] at hit
  split at hit
  · rename_i eq
    subst tid
    cases hit
    exact known (prior old row)
  · exact prior t hit

set_option maxHeartbeats 3200000 in
private theorem execute {k : KernelData} {tid task raw entry child} (h : HandlerState child k)
    (net : OnlyVsockSockets k) (current : k.current = some tid) (found : k.task? tid = some task)
    (phase : task.phase = .syscall entry) (off : tid ≠ pid1) :
    Outcomes (fun g => g = k) ((fun out next => ExecCall.Result child out next ∧ Pres k next)) (Execve.execute raw) := by
  let cleared := k.setTask tid (LinuxLemmas.Execve.limitCleared task)
  let refreshed := k.setTask tid (Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared task))
  have h1 : HandlerState child refreshed := h.setTask found _ (by
    obtain ⟨_,flag⟩ := row_rseq h.facts.tasks found
    change rowView (Rseq.scheduleRefresh task) = _
    unfold rowView Rseq.scheduleRefresh
    simp only [flag]; cases task.rseq <;> rfl) rfl rfl
  have h1L : HandlerState child cleared := h.setTask found _ rfl rfl rfl
  have framed : Pres k refreshed := setKnown found
    (fun ids => ⟨ids.saved, ids.uid, ids.gid, ids.permittedUid, ids.permittedGid⟩)
  have framedL : Pres k cleared := setKnown found
    (fun ids => ⟨ids.saved, ids.uid, ids.gid, ids.permittedUid, ids.permittedGid⟩)
  have ret0 (v) : ∀ g, g = k → (fun out next => ExecCall.Result child out next ∧ Pres k next) (.returns v) g :=
    by
    rintro _ rfl
    exact ⟨.returns v h, id⟩
  have ret1 (v) : ∀ g, g = refreshed → (fun out next => ExecCall.Result child out next ∧ Pres k next) (.returns v) g :=
    by
    rintro _ rfl
    exact ⟨.returns v h1, framed⟩
  have retL (_ : task.credentials.processLimitFlag = .possible) (v) : ∀ g, g = cleared → (fun out next => ExecCall.Result child out next ∧ Pres k next) (.returns v) g :=
    by
    rintro _ rfl
    exact ⟨.returns v h1L, framedL⟩
  have task0 : ∀ g, g = k → g.currentTask? = some task := by
    rintro g rfl; simp [KernelData.currentTask?, current, found]
  have current1 : ∀ g, g = refreshed → g.current = some tid := by rintro g rfl; exact current
  have leaf (work : PendingExec) : Outcomes (fun g => g = refreshed) ((fun out next => ExecCall.Result child out next ∧ Pres k next)) (Execve.complete work) := by
    intro ctx last out same run
    have row : refreshed.task? tid = some (Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared task)) := by
      simp only [refreshed, task?_setTask, ite_true]
    have sk : OnlyVsockSockets ctx.kernel := by rw [same]; exact fun id sock hit => net id sock hit
    exact ⟨ExecCall.complete (task := Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared task)) (same ▸ h1) sk
      (current1 _ same) (same ▸ row) phase off run,
      compose framed (same ▸ complete (task := Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared task)) (same ▸ h1) sk
        (current1 _ same) (same ▸ row) phase off run)⟩
  have peersEmpty : ((k.threadsInOrder task.process).filter (fun x => x.1 != tid)).isEmpty = true := by
    rw [ExitGroupCall.members h.facts.leaders found]; simp
  intro ctx last out start ran
  exact Outcomes.execute (T := fun out next => ExecCall.Result child out next ∧ Pres k next) (raw := raw)
    current found peersEmpty ret0 retL ret1 leaf start ran

theorem execve {s : KernelState} {tid r answers} (mi : MachineInv s) (c : KernelData.PendingSyscall s.external tid)
    (off : tid ≠ pid1) (nr : Engine.syscallNumber c.entry.context = 59)
    (ran : Syscalls.execute s.external (Engine.syscallNumber c.entry.context) (Engine.syscallArguments c.entry.context)
      answers (Engine.cpuInfo P) = .ok r) : Pres s.external r.kernel := by
  obtain ⟨child,facts⟩ := mi.procs
  obtain ⟨cur,found,ph⟩ := pendingSyscall_lookup c
  rw [nr] at ran
  refine (dispatch_rel (R := Pres s.external) (post := fun _ => True)
    (handler := fun raw => growingStacks (Execve.execute raw)) rfl ?_
    (fun h quiet => compose h (transfer (of_tasks quiet.tasks))) ran).1
  intro last out run
  refine ⟨?_, trivial⟩
  apply stack_retries (Q := fun _ k => Pres s.external k) _ run
  intro ctx next out g raw
  have initial := HandlerState.of_machine mi facts
  have h := g.induct_state initial (fun _ _ _ _ _ _ h => h.grow ..)
  have net := g.induct_state (A := OnlyVsockSockets) mi.sockets (by
    intro k id a n m _ safe; unfold StackGrowth.grow; split <;> exact safe)
  have row : ctx.kernel.task? tid = some c.task := by simpa only [KernelData.task?,g.quiet.tasks] using found
  exact compose (transfer (of_tasks g.quiet.tasks)) (execute h net (g.quiet.current.trans cur) row ph off rfl raw).2

end ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases.CredentialLifetime
