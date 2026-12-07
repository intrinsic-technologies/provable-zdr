import ProvableZdr.Gate.Proof.Sub.KfFields.ModelOwnedControl
import ProvableZdr.Gate.Proof.Sub.KfFields.CleanupStores
import ProvableZdr.Gate.Proof.Machine.ProcessExec

namespace ProvableZdr.Gate.Proof.Sub.KfFields.OwnedExec
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open Procs Fields.File7 KernelFrame Walk Execs

/-- Installing the image gives its new space a live owner. A resident model mapping in
the displaced space survives release only when another live task still holds it. -/
theorem installed_release {k built u : KernelData} {tid before after_ departed child fresh image es}
    (old : ModelMappingOwned k) (domain : ProcessDomain k child) (off : tid ≠ pid1)
    (was : k.task? tid = some before) (same : before.space = departed.space)
    (found : built.task? tid = some after_) (slot : after_.space = fresh) (alive : after_.holdsResources = true)
    (init : ∀ t, built.task? pid1 = some t → t.space = ⟨0⟩)
    (spaces : built.spaces = k.spaces.insert fresh image)
    (free : VM.NoKvm built) (net : OnlyVsockSockets built) (released : built.releaseDepartedE [departed] = .ok (u,es)) :
    ModelMappingOwned u := by
  have rows := release_spaces free net released
  have listed : (tid,after_) ∈ Released.live built := List.mem_filter.mpr
    ⟨Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr found,alive⟩
  have nonempty : (Released.live built).isEmpty = false := by
    cases xs : Released.live built with
    | nil => rw [xs] at listed; cases listed
    | cons => rfl
  have selected := (domain.task tid (Std.TreeMap.mem_iff_isSome_getElem?.mpr (Option.isSome_of_eq_some was))).resolve_left off
  intro sid sp hit p mem pg tag model
  by_cases zero : sid = ⟨0⟩
  · exact .inl zero
  right
  have owner {id t} (row : built.task? id = some t) (holds : t.holdsResources = true) (alloc : t.space = sid) :
      ∃ id t, id ≠ pid1 ∧ u.task? id = some t ∧ t.space = sid ∧ t.holdsResources = true := by
    refine ⟨id,t,?_,by simpa only [KernelData.task?,rows.tasks] using row,alloc,holds⟩
    rintro rfl
    exact zero (alloc.symm.trans (init t row))
  by_cases newSpace : fresh = sid
  · exact owner found alive (slot.trans newSpace)
  have origin := rows.origin sid sp hit
  change built.spaces[sid]? = some sp at origin
  rw [spaces, Std.TreeMap.getElem?_insert, ite_eq_right (fun eq => newSpace (Std.LawfulEqCmp.eq_of_compare eq))] at origin
  rcases old sid sp origin p mem pg tag model with root | ⟨id,t,other,row,alloc,_⟩
  · exact (zero root).elim
  have oldId := (domain.task id (Std.TreeMap.mem_iff_isSome_getElem?.mpr (Option.isSome_of_eq_some row))).resolve_left other
  have eq := Option.some.inj (oldId.trans selected.symm)
  subst id
  cases Option.some.inj (was.symm.trans row)
  have oldSpace : sid = departed.space := alloc.symm.trans same
  have remains : (Released.live built).any (fun p => p.2.space == departed.space) = true := by
    cases test : (Released.live built).any (fun p => p.2.space == departed.space) with
    | true => rfl
    | false =>
      have absent := release_erases free net released ⟨nonempty,test⟩
      rw [oldSpace,absent] at hit; contradiction
  obtain ⟨⟨i,t⟩,inside,shares⟩ := List.any_eq_true.mp remains
  obtain ⟨member,held⟩ := List.mem_filter.mp inside
  exact owner (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp member) held ((beq_iff_eq.mp shares).trans oldSpace.symm)

open ExecCall

private abbrev InitSpace (k : KernelData) := ∀ t, k.task? pid1 = some t → t.space = (⟨0⟩ : AddressSpaceId)

private theorem fatal {ctx last : Context} {file out tid caller child}
    (h : HandlerState child ctx.kernel) (old : ModelMappingOwned ctx.kernel) (current : ctx.kernel.current = some tid)
    (found : ctx.kernel.task? tid = some caller) (off : tid ≠ pid1)
    (ran : ((privconst% LinuxUser.Syscalls.Execve LinuxUser.Syscalls.Execve.fatal) file).run ctx =
      .ok (out,last)) : ModelMappingOwned last.kernel := by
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
      ModelMappingOwned last.kernel := by
    obtain ⟨p,group⟩ := row_process h.facts.tasks found
    obtain ⟨parent,parentAt,root⟩ := Option.map_eq_some_iff.mp h.ready.init
    have peer := fatal_has_peer parentAt root diff
    have allow : caller.process.requireNotGlobalInit c.kernel.hostFacts.nestedPidNamespace = .ok () := by
      simp [ProcessId.requireNotGlobalInit, diff]
    rw [fatal_run_with_peer _ (same ▸ group) (same ▸ peer) allow] at run
    cases run
    rw [same]; exact owned_groupExit old _ _ _ _
  exact body clear ran

private theorem complete {ctx last : Context} {tid task entry child work out}
    (old : ModelMappingOwned ctx.kernel) (zero : InitSpace ctx.kernel)
    (h : HandlerState child ctx.kernel) (net : OnlyVsockSockets ctx.kernel)
    (current : ctx.kernel.current = some tid) (found : ctx.kernel.task? tid = some task)
    (ph : task.phase = .syscall entry) (off : tid ≠ pid1)
    (ran : (Execve.complete work).run ctx = .ok (out,last)) :
    ModelMappingOwned last.kernel := by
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

  have tables3 : c3.kernel.spaces = ctx.kernel.spaces := by cases set; rfl
  have rows3 (id : Tid) : c3.kernel.task? id = (ctx.kernel.setTask tid' {task with threadOrder := 0}).task? id := by
    cases set
    rw [task?_setTask]
    simp only [KernelData.task?,Std.TreeMap.get?_eq_getElem?,Std.TreeMap.getElem?_insert,
      Std.TreeMap.getElem?_erase,tid_compare_eq]
    split <;> rfl
  have old3 : ModelMappingOwned c3.kernel := by
    have h3 := owned_set old found (a := {task with threadOrder := 0}) rfl (fun h => h)
    intro sid sp row p mem pg tag model
    have src : ctx.kernel.space? sid = some sp := by simpa only [KernelData.space?,tables3] using row
    rcases h3 sid sp src p mem pg tag model with root | ⟨id,t,other,was,slot,held⟩
    · exact .inl root
    · exact .inr ⟨id,t,other,(rows3 id).trans was,slot,held⟩
  have z3 : InitSpace c3.kernel := by
    intro t got; rw [rows3,task?_setTask,ite_eq_right off] at got; exact zero _ got
  have mem := CleanupStores.exitCleanup start.1.facts.waits cleaned'
  have old4 := Start.owned (k := c3.kernel) (u := c4.kernel) ⟨_, .refl, mem⟩ old3
  have parent4 : c4.kernel.task? pid1 = c3.kernel.task? pid1 := by
    have tables {k u} (m : Procs.MemoryFrame k u) : u.task? pid1 = k.task? pid1 := by cases m; rfl
    exact tables (.of_stores mem)
  have old5 : ModelMappingOwned c5.kernel := by
    rw [eq5]; exact owned_set old4 hit4 rfl (fun h => h)
  have z5 : InitSpace c5.kernel := by
    intro t got; rw [eq5,task?_setTask,ite_eq_right off,parent4] at got; exact z3 _ got
  cases work with
  | killed file _ => exact fatal h5 old5 sel5 row5 off ran
  | install file executable input choice layout stackLimit interpreter =>
    dsimp only at ran
    obtain ⟨failed,c6,asked,ran⟩ := run_bind_ok ran
    have same6 := reads_allocationFailed _ asked
    cases failed with
    | true =>
      simp only [ite_true] at ran
      exact fatal (same6 ▸ h5) (same6 ▸ old5) (same6 ▸ sel5) (same6 ▸ row5) off ran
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
      let fresh : AddressSpaceId := ⟨1 + c6.kernel.spaces.foldl (fun n id _ => max n id.val) 0⟩
      have created : ∃ t, built.task? tid' = some t ∧ t.space = fresh ∧ t.holdsResources = true := by
        unfold built sourceOfRelease
        simp only [KernelData.task?,Std.TreeMap.get?_eq_getElem?,Std.TreeMap.getElem?_insert,tid_compare_eq,ite_true]
        exact ⟨_,rfl,rfl,rfl⟩
      obtain ⟨t,atNew,slot,holds⟩ := created
      apply installed_release (built := built) (same6 ▸ old5) (same6 ▸ h5.facts.domain) off row6 rfl
        atNew slot holds _ rfl hBuilt.noKvm (fun id sock hit => net5 id sock (same6 ▸ hit)) released
      intro t got
      change (c6.kernel.tasks.insert tid' _)[pid1]? = some t at got
      rw [Std.TreeMap.getElem?_insert,ite_eq_right (fun eq => off (Std.LawfulEqCmp.eq_of_compare eq))] at got
      exact z5 _ (same6 ▸ got)

set_option maxHeartbeats 3200000 in
private theorem execute {k : KernelData} {tid task raw entry child} (h : HandlerState child k) (owned : ModelMappingOwned k) (zero : InitSpace k)
    (net : OnlyVsockSockets k) (current : k.current = some tid) (found : k.task? tid = some task)
    (phase : task.phase = .syscall entry) (off : tid ≠ pid1) :
    Outcomes (fun g => g = k) ((fun out k => ExecCall.Result child out k ∧ ModelMappingOwned k)) (Execve.execute raw) := by
  let cleared := k.setTask tid (LinuxLemmas.Execve.limitCleared task)
  let refreshed := k.setTask tid (Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared task))
  have h1 : HandlerState child refreshed := h.setTask found _ (by
    obtain ⟨_,flag⟩ := row_rseq h.facts.tasks found
    change rowView (Rseq.scheduleRefresh task) = _
    unfold rowView Rseq.scheduleRefresh
    simp only [flag]; cases task.rseq <;> rfl) rfl rfl
  have h1L : HandlerState child cleared := h.setTask found _ rfl rfl rfl
  have refreshedOwned : ModelMappingOwned refreshed := owned_set owned found rfl (fun v => v)
  have refreshedOwnedL : ModelMappingOwned cleared := owned_set owned found rfl (fun v => v)
  have refreshedZero : InitSpace refreshed := by
    intro t got; change (k.setTask tid _).task? pid1 = some t at got
    rw [task?_setTask,ite_eq_right off] at got; exact zero _ got
  have refreshedZeroL : InitSpace cleared := by
    intro t got; change (k.setTask tid _).task? pid1 = some t at got
    rw [task?_setTask,ite_eq_right off] at got; exact zero _ got
  have ret0 (v) : ∀ g, g = k → (fun out k => ExecCall.Result child out k ∧ ModelMappingOwned k) (.returns v) g :=
    by
    rintro _ rfl
    exact ⟨.returns v h, owned⟩
  have ret1 (v) : ∀ g, g = refreshed → (fun out k => ExecCall.Result child out k ∧ ModelMappingOwned k) (.returns v) g :=
    by
    rintro _ rfl
    exact ⟨.returns v h1, refreshedOwned⟩
  have retL (_ : task.credentials.processLimitFlag = .possible) (v) : ∀ g, g = cleared → (fun out k => ExecCall.Result child out k ∧ ModelMappingOwned k) (.returns v) g :=
    by
    rintro _ rfl
    exact ⟨.returns v h1L, refreshedOwnedL⟩
  have task0 : ∀ g, g = k → g.currentTask? = some task := by
    rintro g rfl; simp [KernelData.currentTask?, current, found]
  have current1 : ∀ g, g = refreshed → g.current = some tid := by rintro g rfl; exact current
  have leaf (work : PendingExec) : Outcomes (fun g => g = refreshed) ((fun out k => ExecCall.Result child out k ∧ ModelMappingOwned k)) (Execve.complete work) := by
    intro ctx last out same run
    have row : refreshed.task? tid = some (Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared task)) := by
      simp only [refreshed, task?_setTask, ite_true]
    have sk : OnlyVsockSockets ctx.kernel := by rw [same]; exact fun id sock hit => net id sock hit
    exact ⟨ExecCall.complete (task := Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared task)) (same ▸ h1) sk
      (current1 _ same) (same ▸ row) phase off run,
      complete (task := Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared task)) (same ▸ refreshedOwned) (same ▸ refreshedZero) (same ▸ h1) sk
        (current1 _ same) (same ▸ row) phase off run⟩
  have peersEmpty : ((k.threadsInOrder task.process).filter (fun x => x.1 != tid)).isEmpty = true := by
    rw [ExitGroupCall.members h.facts.leaders found]; simp
  intro ctx last out start ran
  exact Outcomes.execute (T := fun out k => ExecCall.Result child out k ∧ ModelMappingOwned k) (raw := raw) current found peersEmpty
    ret0 retL ret1 leaf start ran

theorem dispatch {h s w tid r answers} (inv : Invariant installed h s w)
    (mi : MachineInv s) (old : ModelMappingOwned s.external) (c : KernelData.PendingSyscall s.external tid)
    (nr : Engine.syscallNumber c.entry.context = 59)
    (ran : Syscalls.execute s.external (Engine.syscallNumber c.entry.context)
      (Engine.syscallArguments c.entry.context) answers (Engine.cpuInfo P) = .ok r) : ModelMappingOwned r.kernel := by
  obtain ⟨child,facts⟩ := mi.procs
  obtain ⟨cur,found,ph⟩ := pendingSyscall_lookup c
  have off : tid ≠ pid1 := by
    rintro rfl
    obtain ⟨_,_,regs⟩ := mi.pid1Ctx.pending found ph
    have listed := regs.1.allowed
    rw [nr] at listed; exact absurd listed (by decide)
  rw [nr] at ran
  unfold Syscalls.execute at ran
  have which : catalog.lookup 59 = some (fun raw => growingStacks (Execve.execute raw)) := rfl
  rw [which] at ran
  obtain ⟨last,run,eq⟩ := runOutcome_ok ran
  rw [eq]
  have framed : ExecCall.Result child r.outcome last.kernel ∧ ModelMappingOwned last.kernel := by
    apply (privconst% ProvableZdr.Gate.Proof.Machine.ProcessExec ProvableZdr.Gate.Proof.Procs.ExecCall.driver)
      (Q := fun _ k => ModelMappingOwned k) _ run
    intro out mid body
    apply stack_retries (Q := fun out k => ExecCall.Result child out k ∧ ModelMappingOwned k) _ body
    intro ctx next out g raw
    have initial := HandlerState.of_machine mi facts
    have h := g.induct_state initial (fun _ _ _ _ _ _ h => h.grow ..)
    have net := g.induct_state (A := OnlyVsockSockets) mi.sockets (by
      intro k id a n m _ safe
      unfold StackGrowth.grow; split <;> exact safe)
    have zero : InitSpace ctx.kernel := by
      intro t row
      apply inv.endpoint.refined.machine.images.taskSpace _; simpa only [KernelData.task?,g.quiet.tasks] using row
    have row : ctx.kernel.task? tid = some c.task := by simpa only [KernelData.task?,g.quiet.tasks] using found
    exact execute h (grows_owned g old) zero net (g.quiet.current.trans cur) row ph off rfl raw
  exact framed.2

end ProvableZdr.Gate.Proof.Sub.KfFields.OwnedExec
