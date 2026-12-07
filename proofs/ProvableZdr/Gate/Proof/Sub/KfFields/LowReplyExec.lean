import ProvableZdr.Gate.Proof.Sub.KfFields.LowReplyWalk
import ProvableZdr.Gate.Proof.Sub.KfFields.LowReplyCalls
import ProvableZdr.Gate.Proof.Sub.KfFields.CleanupStores
import ProvableZdr.Gate.Proof.Machine.ProcessExec

namespace ProvableZdr.Gate.Proof.Sub.KfFields.LowReply.Exec
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open Procs KernelFrame Walk Execs Procs.ExecCall Cut.LowResume

/-- On the post-exec kernel, the source zero space survives whenever the target
has one. The prefix facts supply such a space at the final raw result. -/
private def IfPresent (k u : KernelData) : Prop :=
  ∀ sp, u.space? ⟨0⟩ = some sp → Space0Layout k u

private theorem stores {k u} (edits : StoreEdits k u) : Space0Layout k u := by
  induction edits with
  | refl => exact .refl _
  | page copied => exact .copyFilePage copied
  | backing => exact .of_sameSpace0 rfl
  | trans _ _ first second => exact first.trans second

private theorem fatal {ctx last : Context} {file out tid caller child}
    (h : HandlerState child ctx.kernel) (current : ctx.kernel.current = some tid)
    (found : ctx.kernel.task? tid = some caller) (off : tid ≠ pid1)
    (ran : ((privconst% LinuxUser.Syscalls.Execve LinuxUser.Syscalls.Execve.fatal) file).run ctx =
      .ok (out,last)) : Space0Layout ctx.kernel last.kernel := by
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
      Space0Layout ctx.kernel last.kernel := by
    have spaces := (AvoidRel.exit_fatal (P := NoBytes) (same ▸ h.ready) run).2.1
    exact .of_sameSpace0 (by simp only [KernelData.space?, spaces, same])
  exact body clear ran

private theorem complete {ctx last : Context} {tid task entry child work out}
    (h : HandlerState child ctx.kernel) (net : OnlyVsockSockets ctx.kernel)
    (current : ctx.kernel.current = some tid) (found : ctx.kernel.task? tid = some task)
    (ph : task.phase = .syscall entry) (off : tid ≠ pid1)
    (ran : (Execve.complete work).run ctx = .ok (out,last)) :
    IfPresent ctx.kernel last.kernel := by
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

  have layout3 : Space0Layout ctx.kernel c3.kernel := by cases set; exact .of_sameSpace0 rfl
  have layout4 := layout3.trans (stores (CleanupStores.exitCleanup start.1.facts.waits cleaned'))
  have layout5 : Space0Layout ctx.kernel c5.kernel := by
    rw [eq5]
    exact layout4.trans (.of_sameSpace0 rfl)
  cases work with
  | killed file _ => exact fun _ _ => layout5.trans (fatal h5 sel5 row5 off ran)
  | install file executable input choice layout stackLimit interpreter =>
    dsimp only at ran
    obtain ⟨failed,c6,asked,ran⟩ := run_bind_ok ran
    have same6 := reads_allocationFailed _ asked
    cases failed with
    | true =>
      simp only [ite_true] at ran
      exact fun _ _ => layout5.trans (same6 ▸ fatal (same6 ▸ h5) (same6 ▸ sel5) (same6 ▸ row5) off ran)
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
      let beforeRelease {k : KernelData} {t : Task} {u events}
          (_ : k.releaseDepartedE [t] = .ok (u, events)) := k
      let built := beforeRelease released
      have free : VM.NoKvm built := ⟨(same6 ▸ h5.noKvm).files, (same6 ▸ h5.noKvm).vms⟩
      have sockets : OnlyVsockSockets built := fun id sock hit => net5 id sock (same6 ▸ hit)
      have retain := KernelFrame.release_spaces free sockets released
      have inserted : built.space? ⟨0⟩ = c6.kernel.space? ⟨0⟩ := by
        unfold KernelData.space? built beforeRelease
        dsimp only
        rw [Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert]
        split
        · rename_i eq
          have zero := congrArg AddressSpaceId.val (Std.LawfulEqCmp.eq_of_compare eq)
          dsimp only at zero
          omega
        · rfl
      intro sp now
      have previous := retain.origin _ _ now
      exact layout5.trans (.of_sameSpace0 (now.trans (previous.symm.trans (inserted.trans (by rw [same6])))))

set_option maxHeartbeats 3200000 in
private theorem execute {k : KernelData} {tid task raw entry child} (h : HandlerState child k)
    (net : OnlyVsockSockets k) (current : k.current = some tid) (found : k.task? tid = some task)
    (phase : task.phase = .syscall entry) (off : tid ≠ pid1) :
    Outcomes (fun g => g = k) (fun out next => ExecCall.Result child out next ∧ IfPresent k next) (Execve.execute raw) := by
  let cleared := k.setTask tid (LinuxLemmas.Execve.limitCleared task)
  let refreshed := k.setTask tid (Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared task))
  have h1 : HandlerState child refreshed := h.setTask found _ (by
    obtain ⟨_,flag⟩ := row_rseq h.facts.tasks found
    change rowView (Rseq.scheduleRefresh task) = _
    unfold rowView Rseq.scheduleRefresh
    simp only [flag]; cases task.rseq <;> rfl) rfl rfl
  have h1L : HandlerState child cleared := h.setTask found _ rfl rfl rfl
  have ret0 (v : BitVec 64) : ∀ g, g = k → (fun out next => ExecCall.Result child out next ∧ IfPresent k next) (.returns v) g := by
    rintro _ rfl
    exact ⟨.returns v h, fun _ _ => .refl _⟩
  have ret1 (v : BitVec 64) : ∀ g, g = refreshed → (fun out next => ExecCall.Result child out next ∧ IfPresent k next) (.returns v) g := by
    rintro _ rfl
    exact ⟨.returns v h1, fun _ _ => .of_sameSpace0 rfl⟩
  have retL (_ : task.credentials.processLimitFlag = .possible) (v : BitVec 64) : ∀ g, g = cleared → (fun out next => ExecCall.Result child out next ∧ IfPresent k next) (.returns v) g := by
    rintro _ rfl
    exact ⟨.returns v h1L, fun _ _ => .of_sameSpace0 rfl⟩
  have task0 : ∀ g, g = k → g.currentTask? = some task := by
    rintro g rfl; simp [KernelData.currentTask?, current, found]
  have current1 : ∀ g, g = refreshed → g.current = some tid := by rintro g rfl; exact current
  have leaf (work : PendingExec) : Outcomes (fun g => g = refreshed) (fun out next => ExecCall.Result child out next ∧ IfPresent k next) (Execve.complete work) := by
    intro ctx last out same run
    have row : refreshed.task? tid = some (Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared task)) := by
      simp only [refreshed, task?_setTask, ite_true]
    have sk : OnlyVsockSockets ctx.kernel := by rw [same]; exact fun id sock hit => net id sock hit
    refine ⟨ExecCall.complete (task := Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared task)) (same ▸ h1) sk
      (current1 _ same) (same ▸ row) phase off run, ?_⟩
    intro sp now
    have before : Space0Layout k ctx.kernel := .of_sameSpace0 (by rw [same]; rfl)
    exact before.trans (complete (task := Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared task)) (same ▸ h1) sk
      (current1 _ same) (same ▸ row) phase off run sp now)
  have peersEmpty : ((k.threadsInOrder task.process).filter (fun x => x.1 != tid)).isEmpty = true := by
    rw [ExitGroupCall.members h.facts.leaders found]; simp
  intro ctx last out start ran
  exact Outcomes.execute (T := fun out next => ExecCall.Result child out next ∧ IfPresent k next) (raw := raw) current found peersEmpty
    ret0 retL ret1 leaf start ran
/-- Child exec reads its input, updates the caller, installs a fresh nonzero space
and releases the departed resources. Only the retry wrapper can grow space zero. -/
theorem syscall {k raw answers cpu r tid task entry child} (pk : PrefixData k) (floor : Floor0 k)
    (state : HandlerState child k) (net : OnlyVsockSockets k) (cur : k.current = some tid)
    (row : k.task? tid = some task) (phase : task.phase = .syscall entry) (off : tid ≠ pid1)
    (ran : Syscalls.execute k 59 raw answers cpu = .ok r) : BodyResult r.kernel := by
  apply LowReply.dispatch (handler := fun a => growingStacks (Execve.execute a)) rfl _ ran
  intro out last wrapped
  let I (g : KernelData) := HandlerState child g ∧ OnlyVsockSockets g ∧ g.current = some tid ∧ g.task? tid = some task
  have body {g : KernelData} (i : I g) := (privconst% ProvableZdr.Gate.Proof.Machine.PrefixExitExec
    ProvableZdr.Gate.Proof.PrefixExitExec.execveBody_peer) (P := NoBytes) raw i.1.ready i.2.2.1 i.2.2.2 off
      (fun eq => off (congrArg ProcessId.leaderTid ((i.1.facts.leaders _ _ i.2.2.2).symm.trans eq)))
      (congrArg ProcessId.leaderTid (i.1.facts.leaders _ _ i.2.2.2))
      (fun other t found group => congrArg ProcessId.leaderTid
        (((i.1.facts.leaders _ _ found).symm.trans group).trans (i.1.facts.leaders _ _ i.2.2.2)))
  refine growing (I := I) ?_ ?_ ?_ pk ⟨state, net, cur, row⟩ floor wrapped
  · intro g id start count stack _ h _ _
    have quiet := Quiet.grow g ⟨id⟩ start count stack.permissions stack.kind
    exact ⟨h.1.grow .., fun sock t seen => h.2.1 sock t (by
      unfold StackGrowth.grow at seen; split at seen <;> exact seen),
      quiet.current.trans h.2.2.1, by simpa only [KernelData.task?, quiet.tasks] using h.2.2.2⟩
  · intro c sp start count rem data h retry
    exact (privconst% ProvableZdr.Gate.Proof.Machine.PrefixExitExec
      ProvableZdr.Gate.Proof.PrefixExitExec.ExecveBody.grew) (body h) data rfl h.2.2.1 retry
  · intro c next value data h lower accepted
    have post := ((privconst% ProvableZdr.Gate.Proof.Machine.PrefixExitExec
      ProvableZdr.Gate.Proof.PrefixExitExec.ExecveBody.ok) (body h) data rfl h.2.2.1 accepted).1.prefixData data
    obtain ⟨sp, _, _, present, _⟩ := post.bssValid.bssMapping 0x408000 (by decide)
    exact of_layout data post lower
      ((execute h.1 h.2.1 h.2.2.1 h.2.2.2 phase off rfl accepted).2 sp present)

end ProvableZdr.Gate.Proof.Sub.KfFields.LowReply.Exec
