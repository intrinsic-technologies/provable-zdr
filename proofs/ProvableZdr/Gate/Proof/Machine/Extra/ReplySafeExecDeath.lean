import ProvableZdr.Gate.Proof.Machine.Extra.ReplySafeExitGroup
import ProvableZdr.Gate.Proof.Sub.KfSigkill.ExitPublication
import ProvableZdr.Gate.Proof.Machine.ProcessExec

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs Syscalls Walk Execs Procs Procs.ExecCall

private def Dies (tid : Tid) (out : Outcome) (k : KernelData) :=
  out = .exits → k.current = none ∧ (k.task? tid).any (·.exitWork.isNone) = false

private theorem fatal {ctx last : Context} {file out tid caller child entry}
    (h : HandlerState child ctx.kernel) (current : ctx.kernel.current = some tid)
    (found : ctx.kernel.task? tid = some caller) (phase : caller.phase = .syscall entry) (off : tid ≠ pid1)
    (ran : ((privconst% LinuxUser.Syscalls.Execve LinuxUser.Syscalls.Execve.fatal) file).run ctx =
      .ok (out,last)) : Dies tid out last.kernel := by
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
      (run : (Exit.fatal caller.process (.killed Signal.SIGSEGV true)).run c = .ok (out,last)) : Dies tid out last.kernel := by
    obtain ⟨p,group⟩ := row_process h.facts.tasks found
    obtain ⟨parent,parentAt,root⟩ := Option.map_eq_some_iff.mp h.ready.init
    have peer := fatal_has_peer parentAt root diff
    have allow : caller.process.requireNotGlobalInit c.kernel.hostFacts.nestedPidNamespace = .ok () := by
      simp [ProcessId.requireNotGlobalInit, diff]
    rw [fatal_run_with_peer _ (same ▸ group) (same ▸ peer) allow] at run
    cases run
    intro _
    have present : c.kernel.task? tid = some caller := same ▸ found
    have solo := ExitGroupCall.members h.facts.leaders found
    rw [← same] at solo
    obtain ⟨t,w,atT,ex,_⟩ := (privconst% ProvableZdr.Gate.Proof.Machine.Extra.ReplySafeExitGroup
      ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases.ExitGroup.begunRow) present phase solo p (.killed Signal.SIGSEGV true)
    exact ⟨rfl,by rw [atT]; simp [Task.exitWork,ex]⟩
  exact body clear ran

private theorem completeDies {ctx last : Context} {tid task entry child work out}
    (h : HandlerState child ctx.kernel) (net : OnlyVsockSockets ctx.kernel)
    (current : ctx.kernel.current = some tid) (found : ctx.kernel.task? tid = some task)
    (ph : task.phase = .syscall entry) (off : tid ≠ pid1)
    (ran : (Execve.complete work).run ctx = .ok (out,last)) :
    Dies tid out last.kernel := by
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
  cases work with
  | killed file _ => exact fatal h5 sel5 row5 ph off ran
  | install file executable input choice layout stackLimit interpreter =>
    dsimp only at ran
    obtain ⟨failed,c6,asked,ran⟩ := run_bind_ok ran
    have same6 := reads_allocationFailed _ asked
    cases failed with
    | true => exact fatal (caller := clean) (same6 ▸ h5) (same6 ▸ sel5) (same6 ▸ row5) ph off ran
    | false =>
      simp only [Bool.false_eq_true,ite_false] at ran
      have ran := Transfers.run_get_bind ran
      obtain ⟨_,_,_,ran⟩ := run_bind_ok ran
      obtain ⟨_,_,_,ran⟩ := run_bind_ok ran
      obtain ⟨_,_,_,ran⟩ := run_bind_ok ran
      obtain ⟨_,_,_,tail⟩ := run_bind_ok ran
      cases tail
      exact nofun

set_option maxHeartbeats 3200000 in
private theorem bodyDies {k : KernelData} {tid task raw entry child} (h : HandlerState child k)
    (net : OnlyVsockSockets k) (current : k.current = some tid) (found : k.task? tid = some task)
    (phase : task.phase = .syscall entry) (off : tid ≠ pid1) :
    Outcomes (fun g => g = k) (Dies tid) (Execve.execute raw) := by
  let cleared := k.setTask tid (LinuxLemmas.Execve.limitCleared task)
  let refreshed := k.setTask tid (Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared task))
  have h1 : HandlerState child refreshed := h.setTask found _ (by
    obtain ⟨_,flag⟩ := row_rseq h.facts.tasks found
    change rowView (Rseq.scheduleRefresh task) = _
    unfold rowView Rseq.scheduleRefresh
    simp only [flag]; cases task.rseq <;> rfl) rfl rfl
  have h1L : HandlerState child cleared := h.setTask found _ rfl rfl rfl
  have ret0 (v) : ∀ g, g = k → Dies tid (.returns v) g :=
    fun _ _ => nofun
  have ret1 (v) : ∀ g, g = refreshed → Dies tid (.returns v) g := fun _ _ => nofun
  have retL (_ : task.credentials.processLimitFlag = .possible) (v) : ∀ g, g = cleared → Dies tid (.returns v) g := fun _ _ => nofun
  have task0 : ∀ g, g = k → g.currentTask? = some task := by
    rintro g rfl; simp [KernelData.currentTask?, current, found]
  have current1 : ∀ g, g = refreshed → g.current = some tid := by rintro g rfl; exact current
  have leaf (work : PendingExec) : Outcomes (fun g => g = refreshed) (Dies tid) (Execve.complete work) := by
    intro ctx last out same run
    have row : refreshed.task? tid = some (Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared task)) := by
      simp only [refreshed, task?_setTask, ite_true]
    exact completeDies (task := Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared task)) (same ▸ h1)
      (by rw [same]; exact fun id sock hit => net id sock hit) (current1 _ same) (same ▸ row) phase off run
  have peersEmpty : ((k.threadsInOrder task.process).filter (fun x => x.1 != tid)).isEmpty = true := by
    rw [ExitGroupCall.members h.facts.leaders found]; simp
  intro ctx last out same run
  exact Outcomes.execute (raw := raw) current found peersEmpty ret0 retL ret1 leaf same run

theorem execDeath {h s tid answers r} (src : SourceFacts h s)
    (call : KernelData.PendingSyscall s.external tid) (off : tid ≠ pid1)
    (ran : execute s.external 59 (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r)
    (died : r.outcome = .exits) : replySafe.Direct tid r := by
  obtain ⟨cur,found,phase⟩ := pendingSyscall_lookup call
  obtain ⟨child,facts⟩ := src.machine.procs
  obtain ⟨last,body,post⟩ := (privconst% ProvableZdr.Gate.Proof.Sub.KfSigkill.ExitPublication
    ProvableZdr.Gate.Proof.KfSigkill.ExitPub.dispatch_exits)
    (show catalog.lookup 59 = some (fun raw => growingStacks (Execve.execute raw)) from rfl) ran
  have safe := retry_exit (P := fun k => HandlerState child k ∧ OnlyVsockSockets k ∧
      k.current = some tid ∧ k.task? tid = some call.task) (Q := Dies tid)
    (ctx := (⟨s.external,answers,[],none,Engine.cpuInfo P⟩ : Context))
    (body := Execve.execute (Engine.syscallArguments call.entry.context))
    (fun k id start count perm kind old => ⟨old.1.grow id start count perm kind,by
      unfold StackGrowth.grow; split <;> exact old.2⟩)
    (fun {c l v} st run => bodyDies st.1 st.2.1 st.2.2.1 st.2.2.2 phase off rfl run)
    ⟨.of_machine src.machine facts,src.machine.sockets,cur,found⟩ body
  obtain ⟨idle,row⟩ := safe died
  simp [replySafe.Direct,died,(post died).1,row,idle]

end ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases
