import ProvableZdr.Gate.Proof.Sub.KfSigkill.ChildQueuesHandlers
import ProvableZdr.Gate.Proof.Sub.KfSigkill.SigPlain
import ProvableZdr.Gate.Proof.Machine.Extra.ReplySafeCases
import ProvableZdr.Gate.Proof.Machine.Extra.ExitReply
import ProvableZdr.Gate.Proof.Machine.ProcessExitGroup
import ProvableZdr.Gate.Proof.Machine.Extra.ReplySafeExecInstall
import ProvableZdr.Gate.Proof.Machine.Extra.ReplySafeExecDeath
import ProvableZdr.Gate.Proof.Machine.KernelFrame.ReplyHandlers
import ProvableZdr.Gate.Proof.Sub.ExecIsolation.ExecReplyPath

/-! # The pre-exec caller's own queue (`HandlerQueues`, second half)

A pre-exec child issues only `childGateNumbers` (`ChildGateCalls.pending`). While it has no exit
work, its own queue gains nothing from any of them but `write`, and its mask is kept:
* `dup2` (33), `setresuid`/`setresgid` (117/119), `prlimit64` (302): a `SetterFrame` keeps every
  signal view;
* `pause` (34): the caller's row is set blocked;
* `execve` (59): an errno return keeps the row or clears its RLIMIT_NPROC flag (`execute_returns`),
  a new image keeps the queue (`exec_read`), a loader death leaves exit work (`execDeath`);
* `exit_group` (231): the caller is gone or has exit work (a copy of `ReplySafeExitGroup`'s walk,
  whose lemmas are private).

`write` (1) is the case `WriteOwner` (`ChildQueuesWrite`): without a reader of the status pipe,
`Pipe.writePass` sends the caller SIGPIPE, which its unblocked mask makes fatal. -/

/-! ## Copy of `Machine/Extra/ReplySafeExitGroup.lean` (private lemmas), to the caller's exit work -/

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases.ExitGroup.QueueCopy
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs Syscalls Procs Procs.ExitGroupCall Walk

private def Exiting (tid : Tid) (k : KernelData) : Prop :=
  k.current = none ∧ (k.task? tid).any (·.exitWork.isNone) = false

private theorem stageExiting {ctx last : Context} {tid task work clear out child}
    (a : Active child ctx.kernel) (cur : ctx.kernel.current = some tid) (row : ctx.kernel.task? tid = some task)
    (phase : task.phase = .exiting work) (off : tid ≠ pid1)
    (ran : (Exit.advance work clear).run ctx = .ok (out,last)) : Exiting tid last.kernel := by
  cases st : work.stage with
  | cleanup =>
    obtain ⟨_,mid,next,mem,eq⟩ := exit_cleanup_body a.handler.facts cur row st ran
    have atMid : mid.task? tid = some task := by cases mem; exact row
    rw [eq]
    exact ⟨rfl,by change ((mid.modifyTask tid _).task? tid).any _ = false; simp [Procs.task?_modifyTask,atMid,Task.exitWork]⟩
  | release =>
    obtain ⟨k,packet,es,grows,cpu⟩ := ctx
    have sockets : OnlyVsockSockets k := a.sockets
    obtain ⟨_,_,_,tasks,_⟩ := exit_release_body a.handler sockets cur row phase st ran
    rw [VM.exit_release_run k tid task work clear packet es grows cpu cur row st] at ran
    cases released : (VM.finishExitStage k tid work .notify).releaseDeparted [task] with
    | error err => rw [released] at ran; cases ran
    | ok u =>
      rw [released] at ran
      cases ran
      -- lean-x86: `releaseDeparted` returns the kernel; `release_idle` reads the `releaseDepartedE`
      -- shim.
      refine ⟨(privconst% ProvableZdr.Gate.Proof.Machine.Extra.ExitReply
        ProvableZdr.Gate.Proof.Extra.KernelStop.release_idle) (k := VM.finishExitStage k tid work .notify) sockets rfl
        (KernelData.releaseDepartedE_of_ok released),?_⟩
      have hit : u.task? tid = (VM.finishExitStage k tid work .notify).task? tid := congrArg (·.get? tid) tasks
      rw [hit,VM.finishExitStage_task,ite_eq_left rfl,show k.task? tid = some task from row]
      rfl
  | notify =>
    obtain ⟨_,retired,status,reported,events,retire,finished⟩ := exit_notify_finish a.handler.facts off cur row st ran
    have choice := retire.finish_choices a.handler.facts a.init a.quiet a.handler.ready.actions off finished
    have gone := (retire.finish_removed a.handler.facts a.init a.quiet a.handler.ready.actions off a.handler.empty finished).2
    refine ⟨?_,by rw [gone]; rfl⟩
    rcases choice with eq | eq <;> rw [eq] <;> exact retire.idle

private def duePass (tid : Tid) (clear : Option Bool) (due : Task.ExitWork → Bool) (_ : PUnit) :
    SysM (ForInStep PUnit) := do
  let k := (← get).kernel
  if let some work := (k.task? tid).bind Task.exitWork then
    if due work then
      setKernel {k with current := some tid}
      let _ ← Exit.advance work clear
  pure (.yield ⟨⟩)

private theorem passExiting {child tid clear test} {c last : Context} {v}
    (st : State tid child {c.kernel with current := none}) (off : tid ≠ pid1)
    (skip : Exiting tid c.kernel ∨ ∃ t w, c.kernel.task? tid = some t ∧ t.phase = .exiting w ∧ test w = true)
    (ran : (duePass tid clear test ⟨⟩).run c = .ok (v,last)) :
    State tid child {last.kernel with current := none} ∧ Exiting tid last.kernel := by
  have idle (bad : ∀ t w, c.kernel.task? tid = some t → t.phase = .exiting w → test w = true → False)
      (eq : last = c) : State tid child {last.kernel with current := none} ∧ Exiting tid last.kernel := by
    subst last
    exact ⟨st,skip.elim id (fun ⟨t,w,r,p,tr⟩ => (bad t w r p tr).elim)⟩
  unfold duePass at ran
  have ran := Transfers.run_get_bind ran
  dsimp only at ran
  split at ran
  · rename_i w workAt
    split at ran
    · obtain ⟨_,c1,set,rest⟩ := run_bind_ok ran
      cases set
      obtain ⟨_,c2,advanced,tail⟩ := run_bind_ok rest
      cases tail
      cases hit : c.kernel.task? tid with
      | none => rw [hit] at workAt; cases workAt
      | some t =>
        have phase : t.phase = .exiting w := by
          rw [hit] at workAt
          change t.exitWork = some w at workAt
          unfold Task.exitWork at workAt
          split at workAt <;> cases workAt
          assumption
        cases st with
        | removed _ gone => exact (Option.some_ne_none _ (hit.symm.trans gone)).elim
        | active a =>
          have f := a.handler.facts.select (t := tid) (target := t) hit
            (fun _ _ h => by rw [phase] at h; cases h) (fun h => by rw [phase] at h; cases h) (by rw [phase]; rfl)
          let selected := a.selection (some tid) f
          exact ⟨selected.stage (ctx := {c with kernel := {c.kernel with current := some tid}})
            rfl hit phase off advanced,stageExiting (ctx := {c with kernel := {c.kernel with current := some tid}})
            selected rfl hit phase off advanced⟩
    · rename_i miss
      cases ran
      apply idle _ rfl
      intro t other row ph tr
      have ew : t.exitWork = some other := by simp [Task.exitWork,ph]
      rw [row] at workAt
      change t.exitWork = some w at workAt
      cases Option.some.inj (workAt.symm.trans ew)
      exact miss tr
  · rename_i absent
    cases ran
    apply idle _ rfl
    intro t other row ph _
    simp [row,Task.exitWork,ph] at absent

private def entering (work : Task.ExitWork) := work.childTidStore.isSome || !work.pfExiting

private theorem stagesExiting {ctx last : Context} {tid child clear v}
    (a : Active child {ctx.kernel with current := none}) (off : tid ≠ pid1)
    (begun : ∃ t w, ctx.kernel.task? tid = some t ∧ t.phase = .exiting w ∧ w.pfExiting = false)
    (ran : (Exit.runStages tid [.cleanup,.release,.notify] clear).run ctx = .ok (v,last)) :
    Exiting tid last.kernel := by
  let rest : List (Task.ExitWork → Bool) := entering ::
    ([.cleanup,.release,.notify] : List Task.ExitStage).map fun stage w => w.stage == stage
  change (do
    let _ ← forIn (entering :: rest) PUnit.unit (duePass tid clear)
    pure () : SysM Unit).run ctx = .ok (v,last) at ran
  obtain ⟨_,_,looped,tail⟩ := run_bind_ok ran
  cases tail
  rw [List.forIn_cons] at looped
  obtain ⟨step,mid,first,remain⟩ := run_bind_ok looped
  obtain ⟨t,w,row,phase,unentered⟩ := begun
  have after := passExiting (.active a) off (.inr ⟨t,w,row,phase,by simp [entering,unentered]⟩) first
  cases step with
  | done p => cases remain; exact after.2
  | yield p =>
    exact (loop_kept (I := fun k => State tid child {k with current := none} ∧ Exiting tid k)
      rest (duePass tid clear)
      (fun due _ _ _ _ state body => passExiting state.1 off (.inl state.2) body) after remain).2

private theorem begunRow {k : KernelData} {tid t entry} (row : k.task? tid = some t)
    (phase : t.phase = .syscall entry) (solo : k.threadsInOrder t.process = [(tid,t)]) (p : Process) (status) :
    let after := VM.startGroupExitMembers k t.process p status (k.threadsInOrder t.process)
    ∃ next work, after.task? tid = some next ∧ next.phase = .exiting work ∧ work.pfExiting = false := by
  let filtered := {k with pendingExecs := k.pendingExecs.filter fun key _ => !(k.task? key).any (fun (m : Task) => m.process == t.process)}
  let actual := p.groupExit.getD status
  let marked := filtered.modifyProcess t.process (fun g => {g with groupExit := some actual})
  have noWake := (privconst% LinuxUserProofs.VM.ExitStaged LinuxUserProofs.VM.retargetSignals_lone)
    (k := marked) (task := t) (t := tid) (member := t) (show marked.threadsInOrder t.process = _ from solo) (~~~t.blockedSignals)
  unfold VM.startGroupExitMembers
  rw [solo]
  change ∃ next work, (Exit.beginThread marked tid t actual false).task? tid = some next ∧ next.phase = .exiting work ∧ work.pfExiting = false
  simp only [Exit.beginThread,Id.run,Task.exitWork,phase,Option.isSome_none,Bool.false_eq_true,ite_false,noWake]
  have seen : marked.task? tid = some t := row
  split <;> change ∃ next work, (marked.modifyTask tid _).task? tid = some next ∧ next.phase = .exiting work ∧ work.pfExiting = false <;>
    rw [Procs.task?_modifyTask,ite_eq_left rfl,seen] <;> exact ⟨_,_,rfl,rfl,rfl⟩

private theorem committedRow {ctx last : Context} {tid t entry ids status child}
    (a : Active child ctx.kernel) (row : ctx.kernel.task? tid = some t) (phase : t.phase = .syscall entry)
    (ran : ((privconst% LinuxUser.Syscalls.Exit LinuxUser.Syscalls.Exit.commitGroup) t.process status).run ctx = .ok (ids,last)) :
    ∃ next work, last.kernel.task? tid = some next ∧ next.phase = .exiting work ∧ work.pfExiting = false := by
  rw [Files.commit_group_eq] at ran
  simp only [StateT.run_bind,StateT.run_get,pure_bind] at ran
  cases group : ctx.kernel.process? t.process with
  | none => rw [group] at ran; cases ran
  | some p =>
    rw [group] at ran
    cases ran
    exact begunRow row phase (members a.handler.facts.leaders row) p status

private theorem groupExiting {ctx last : Context} {tid task entry status out child}
    (a : Active child ctx.kernel) (cur : ctx.kernel.current = some tid) (row : ctx.kernel.task? tid = some task)
    (phase : task.phase = .syscall entry) (off : tid ≠ pid1)
    (ran : (Exit.group status).run ctx = .ok (out,last)) : out = .exits ∧ Exiting tid last.kernel := by
  unfold Exit.group at ran
  obtain ⟨caller,c1,getId,ran⟩ := run_bind_ok ran
  obtain ⟨eq1,selected⟩ := run_getCurrent getId
  rw [eq1] at ran
  clear eq1 c1 getId
  obtain rfl : tid = caller := Option.some.inj (cur.symm.trans selected)
  obtain ⟨running,c2,getTask,ran⟩ := run_bind_ok ran
  obtain ⟨eq2,hit⟩ := run_getCurrentTask getTask
  rw [eq2] at ran
  clear eq2 c2 getTask
  obtain rfl : task = running := by simpa [KernelData.currentTask?,cur,row] using hit
  have ran := Transfers.run_get_bind ran
  dsimp only at ran
  obtain ⟨_,c3,checked,ran⟩ := run_bind_ok ran
  rw [Files.check_init_exit_eq] at checked
  cases allowed : task.process.requireNotGlobalInit ctx.kernel.hostFacts.nestedPidNamespace with
  | error e => rw [allowed] at checked; cases checked
  | ok permitted =>
    simp only [allowed,liftRequire] at checked
    cases checked
    obtain ⟨ids,c4,committed,ran⟩ := run_bind_ok ran
    have solo := (Files.commit_group_frame committed).1.trans (members a.handler.facts.leaders row)
    have after := commit a row off committed
    have begun := committedRow a row phase committed
    have ran := run_unless ran
    obtain ⟨yield,c5,asked,ran⟩ := run_bind_ok ran
    have same5 := Reads.yieldChoice asked
    split at ran
    · obtain ⟨_,_,set,finish⟩ := run_bind_ok ran
      cases set; cases finish
      obtain ⟨t,w,atT,ex,_⟩ := begun
      exact ⟨rfl,rfl,by change (c5.kernel.task? tid).any _ = _; rw [same5,atT]; simp [Task.exitWork,ex]⟩
    · have ran := Transfers.run_get_bind ran
      try dsimp only at ran
      obtain ⟨choice,c6,read,ran⟩ := run_bind_ok ran
      have same6 := Reads.lastHolder _ _ read
      have finish {clear : Option Bool} {f : Tid × Task → PUnit → SysM (ForInStep PUnit)} {o : Outcome} {l : Context}
          (idle : ∀ x r, (x.fst != tid && ids.any fun m => m.fst == x.fst) = false → f x r = pure (.yield ⟨⟩))
          (body : (do
            Exit.runStages tid [.cleanup,.release,.notify] clear
            forIn c5.kernel.tasks.toList PUnit.unit f
            pure Outcome.exits).run c6 = .ok (o,l)) : o = .exits ∧ Exiting tid l.kernel := by
        obtain ⟨_,c7,staged,body⟩ := run_bind_ok body
        have reached := stagesExiting (same6 ▸ same5 ▸ after) off (same6 ▸ same5 ▸ begun) staged
        obtain ⟨_,c8,looped,tail⟩ := run_bind_ok body
        cases tail
        refine ⟨rfl,loop_kept (I := Exiting tid) _ _ (fun x _ c l v old step => ?_) reached looped⟩
        have skip : (x.fst != tid && ids.any fun m => m.fst == x.fst) = false := by
          rw [solo]
          by_cases eq : x.1 = tid <;> simp [eq, Ne.symm]
        rw [idle x ⟨⟩ skip] at step
        cases step; exact old
      -- lean-x86: the holder comes from `LastHolderChoice.read`, and the stages follow directly.
      obtain ⟨holder,admitted⟩ := choice
      try dsimp only at ran
      exact finish (fun x r skip => by simp only [skip,Bool.false_eq_true,↓reduceIte]) ran

/-- `exit_group` by a pre-exec child leaves it gone or with exit work (`exitGroupCompleted`'s walk). -/
theorem exitGroup_exiting {h s tid answers r} (src : SourceFacts h s)
    (call : KernelData.PendingSyscall s.external tid) (number : Engine.syscallNumber call.entry.context = 231)
    (ran : execute s.external 231 (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) :
    (r.kernel.task? tid).any (·.exitWork.isNone) = false := by
  obtain ⟨current,found,phase⟩ := pendingSyscall_lookup call
  have off : tid ≠ pid1 := by
    rintro rfl
    obtain ⟨_,_,regs⟩ := src.machine.pid1Ctx.pending found phase
    have mem := regs.1.allowed
    rw [number] at mem
    exact absurd mem (by decide)
  obtain ⟨child,facts⟩ := src.machine.procs
  let op := ExitGroup.execute ((Engine.syscallArguments call.entry.context).arg1.setWidth 32)
  have which : catalog.lookup 231 = some (fun raw => growingStacks (ExitGroup.execute (raw.arg1.setWidth 32))) := rfl
  unfold execute at ran
  rw [which] at ran
  obtain ⟨last,accepted,kernel⟩ := runOutcome_ok ran
  unfold withDriverReleaseOnReturn at accepted
  obtain ⟨out,mid,body,tail⟩ := run_bind_ok accepted
  obtain ⟨rfl,_,row⟩ := retry_exit (body := op) (ctx := ⟨s.external,answers,[],none,Engine.cpuInfo P⟩)
    (P := fun k => Active child k ∧ k.current = some tid ∧ k.task? tid = some call.task)
    (Q := fun o k => o = .exits ∧ Exiting tid k)
    (fun k id addr n perm kind hold => ⟨hold.1.grow id addr n perm kind,by unfold StackGrowth.grow; split <;> exact hold.2⟩)
    (fun hold one => groupExiting hold.1 hold.2.1 hold.2.2 phase off one)
    ⟨Active.of_machine src.machine facts,current,found⟩ body
  obtain ⟨_,midEq⟩ := Prod.mk.inj (Except.ok.inj tail)
  rw [kernel, ← midEq]
  exact row

end ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases.ExitGroup.QueueCopy

namespace ProvableZdr.Gate.Proof.KfSigkill
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls LinuxUserProofs
open ProvableZdr.Gate.Proof

namespace ChildQueues

/-- A body that only drops queue entries, through the catalog dispatch and the driver sweep. -/
theorem sub_dispatch {k : KernelData} {nr : BitVec 64} {raw answers cpu result} {handler : Handler}
    (which : catalog.lookup nr = some handler)
    (body : ∀ {last out}, (handler raw).run { kernel := k, answers := answers, cpu := cpu } = .ok (out, last) →
      QueueSub k last.kernel)
    (done : Syscalls.execute k nr raw answers cpu = .ok result) : QueueSub k result.kernel :=
  (Walk.dispatch_rel (R := QueueSub k) (post := fun _ => True) which (fun ran => ⟨body ran, trivial⟩)
    (fun old quiet => old.trans (QueueSub.of_eqs quiet.tasks quiet.processes)) done).1

/-! ## The setters and `pause` -/

theorem sub_302 {k : KernelData} {raw answers cpu r} (ran : Syscalls.execute k 302 raw answers cpu = .ok r) :
    QueueSub k r.kernel :=
  QueueSub.of_setter (SetterFrame.prlimit ran).1

theorem sub_33 {k : KernelData} {raw answers cpu r} (sockets : OnlyVsockSockets k)
    (ran : Syscalls.execute k 33 raw answers cpu = .ok r) : QueueSub k r.kernel := by
  have placement : ∀ {ctx next : Context} {v},
      (Files.Dup2.execute (Files.Dup2.Arguments.decode raw)).run ctx = .ok (v,next) →
      next.kernel = ctx.kernel ∨ ∃ table fd entry,
        let installed := ctx.kernel.modifyFileTable table (·.insert fd entry)
        next.kernel = installed ∨ ∃ old es, installed.releaseOpenFileCheckedE old = .ok (next.kernel,es) := by
    intro ctx next v body
    exact Files.Dup.body _ body
  exact QueueSub.of_setter (dup2_dispatch_from_placement placement sockets ran).1

theorem sub_cred {k : KernelData} {nr raw answers cpu r} (number : nr = 117 ∨ nr = 119)
    (ran : Syscalls.execute k nr raw answers cpu = .ok r) : QueueSub k r.kernel := by
  obtain ⟨processes, views, _, _⟩ := CredentialFrame.dispatch number ran
  refine QueueSub.of_setter ⟨views, ?_⟩
  have eq := congrArg Prod.fst processes
  change r.kernel.processes = k.processes at eq
  intro q
  simpa only [KernelData.process?, eq]

theorem sub_34 {k : KernelData} {raw answers cpu r} (ran : Syscalls.execute k 34 raw answers cpu = .ok r) :
    QueueSub k r.kernel := by
  have which : catalog.lookup 34 = some (fun _ => Pause.execute) := rfl
  apply sub_dispatch which (done := ran)
  intro last out body
  obtain ⟨_, tid, t, en, sel, found, phase, kernel⟩ := Contracts.Attempt.block_run_frame body
  rw [kernel]
  exact QueueSub.setTask found _ (fun _ m => m)

/-! ## `execve` -/

open Sub.ExecIsolation Sub.ExecIsolation.ExecReplyPathProof in
/-- An errno return of the child's `execve` keeps its queue (`execute_returns` through the stack
retries, as in `ReplySafeExec.execReturns`). -/
theorem exec_row {s : KernelState} {tid : Tid} {answers r v} (mi : MachineInv s)
    (call : KernelData.PendingSyscall s.external tid) (nr : Engine.syscallNumber call.entry.context = 59)
    (ran : Syscalls.execute s.external 59 (Engine.syscallArguments call.entry.context) answers
      (Engine.cpuInfo P) = .ok r)
    (out : r.outcome = .returns v) :
    ∃ t, r.kernel.task? tid = some t ∧ t.pendingSignals = call.task.pendingSignals ∧
      t.blockedSignals = call.task.blockedSignals := by
  obtain ⟨cur,found,_⟩ := pendingSyscall_lookup call
  obtain ⟨child,leader,only,init,initRow,holds,differs,apart⟩ := child_start mi call nr
  obtain ⟨_,facts⟩ := mi.procs
  obtain ⟨mid,body,sweep⟩ := dispatch_exact
    (show catalog.lookup 59 = some (fun raw => growingStacks (Execve.execute raw)) from rfl) ran
  rw [out] at body
  let normal := fun (o : Outcome) (k : KernelData) =>
    o = .returns v → VM.NoKvm k ∧ ∃ t, k.task? tid = some t ∧ t.pendingSignals = call.task.pendingSignals ∧
      t.blockedSignals = call.task.blockedSignals
  have good (c last : Context) (o : Outcome) (grown : KernelFrame.Grows s.external c.kernel)
      (stage : (Execve.execute (Engine.syscallArguments call.entry.context)).run c = .ok (o,last)) :
      normal o last.kernel := by
    intro result
    subst o
    have lookup (q : Tid) : c.kernel.task? q = s.external.task? q := by
      simp only [KernelData.task?,grown.quiet.tasks]
    have state := Extra.KernelStop.CopyGrowth.kernel_after_growth grown
    have sockets : OnlyVsockSockets c.kernel := by rw [state]; exact mi.sockets
    have selected := grown.quiet.current.trans cur
    have located := (lookup tid).trans found
    have free : VM.NoKvm c.kernel := by rw [state]; exact ⟨mi.pid1.noKvm.files,mi.pid1.noKvm.vms⟩
    have post := (execute_returns (init := init) sockets selected located child leader
      (fun q t seen => only q t ((lookup q).symm.trans seen))
      (fun q t seen same => congrArg ProcessId.leaderTid ((facts.leaders _ _ ((lookup q).symm.trans seen)).symm.trans
        (same.trans (facts.leaders _ _ found))))
      ((lookup _).trans initRow) apart holds differs rfl stage).2 v rfl
    rcases post with same | cleared | cleared
    · rw [same]
      exact ⟨free, call.task, located, rfl, rfl⟩
    · rw [cleared]
      exact ⟨⟨free.files, free.vms⟩, LinuxLemmas.Execve.limitCleared call.task,
        by rw [task?_setTask, if_pos rfl], rfl, rfl⟩
    · rw [cleared]
      exact ⟨⟨free.files, free.vms⟩, Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared call.task),
        by rw [task?_setTask, if_pos rfl], rfl, rfl⟩
  obtain ⟨clean, row⟩ := (KernelFrame.stack_retries (Q := normal) (fun {c l o} grow => good c l o grow) body) rfl
  rw [sweep clean]
  exact row

open Sub.ExecIsolation Sub.ExecIsolation.ExecReplyPathProof in
/-- The child's `execve`: its own queue is kept, or it ends with exit work. -/
theorem exec_owner {h s answers r tid} (src : SourceFacts h s)
    (call : KernelData.PendingSyscall s.external tid) (nr : Engine.syscallNumber call.entry.context = 59)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) :
    OwnerKeeps tid s.external r.kernel := by
  obtain ⟨_, found, _⟩ := pendingSyscall_lookup call
  have child := (child_start src.machine call nr).1
  have ran59 : Syscalls.execute s.external 59 (Engine.syscallArguments call.entry.context) answers
      (Engine.cpuInfo P) = .ok r := nr ▸ ran
  intro t got active
  cases out : r.outcome with
  | returns v =>
    obtain ⟨t', row, same, masks⟩ := exec_row src.machine call nr ran59 out
    rw [row] at got
    cases got
    exact ⟨fun i mem => .inl ⟨call.task, found, same ▸ mem⟩,
      fun old was => by rw [found] at was; cases was; exact masks⟩
  | executes ip sp =>
    obtain ⟨v, _, task, read⟩ := exec_read src.machine call nr ran out
      (S := fun _ => True) trivial (fun _ _ _ => trivial)
    have row := read.installed.1
    have queues : v.fresh.pendingSignals = call.task.pendingSignals := by
      rw [read.fresh, ExecRead.cleared, task]; rfl
    have masks : v.fresh.blockedSignals = call.task.blockedSignals := by
      rw [read.fresh, ExecRead.cleared, task]; rfl
    rw [row] at got
    cases got
    exact ⟨fun i mem => .inl ⟨call.task, found, queues ▸ mem⟩,
      fun old was => by rw [found] at was; cases was; exact masks⟩
  | exits =>
    have direct := Extra.KernelStop.ReplyCases.execDeath src call child ran59 out
    simp [replySafe.Direct, out, got, active] at direct
  | blocked => exact (not_blocked call src.machine nr ran out).elim
  | restores context fp =>
    exact ((KernelFrame.childExecveFilesFilters src.machine call nr ran).2 context fp out).elim

/-! ## The gate calls -/

/-- The pre-exec caller's `write` (1) to its status pipe keeps its own queue and mask (proved in
`ChildQueuesWrite`). -/
def WriteOwner : Prop :=
  ∀ {h s w answers t r} (_ : Invariant installed h s w) (_ : SourceFacts h s) (_ : Extra.ChildQueues s),
    s.external.current = some t → ∀ (call : KernelData.PendingSyscall s.external t), PreExec s t →
    Engine.syscallNumber call.entry.context = 1 →
    Syscalls.execute s.external 1 (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r →
    OwnerKeeps t s.external r.kernel

private theorem gateCases : ∀ n ∈ childGateNumbers, n ≠ 1 →
    n = 33 ∨ n = 34 ∨ n = 59 ∨ n = 117 ∨ n = 119 ∨ n = 231 ∨ n = 302 := by
  decide

/-- Every gate call of a pre-exec caller but `write` keeps its own queue. -/
theorem owner_gate {h s answers t r} (src : SourceFacts h s) (call : KernelData.PendingSyscall s.external t)
    (pre : PreExec s t)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r)
    (notWrite : (Engine.syscallNumber call.entry.context).toNat ≠ 1) : OwnerKeeps t s.external r.kernel := by
  have mi := src.machine
  have allowed := (mi.childCalls.gate.pending t pre.1 call pre.2.1).allowed
  rcases gateCases _ allowed notWrite with n | n | n | n | n | n | n
  · have nr : Engine.syscallNumber call.entry.context = 33 := BitVec.eq_of_toNat_eq n
    rw [nr] at ran
    exact .of_sub (sub_33 mi.sockets ran)
  · have nr : Engine.syscallNumber call.entry.context = 34 := BitVec.eq_of_toNat_eq n
    rw [nr] at ran
    exact .of_sub (sub_34 ran)
  · exact exec_owner src call (BitVec.eq_of_toNat_eq n) ran
  · have nr : Engine.syscallNumber call.entry.context = 117 := BitVec.eq_of_toNat_eq n
    rw [nr] at ran
    exact .of_sub (sub_cred (.inl rfl) ran)
  · have nr : Engine.syscallNumber call.entry.context = 119 := BitVec.eq_of_toNat_eq n
    rw [nr] at ran
    exact .of_sub (sub_cred (.inr rfl) ran)
  · have nr : Engine.syscallNumber call.entry.context = 231 := BitVec.eq_of_toNat_eq n
    rw [nr] at ran
    have gone := Extra.KernelStop.ReplyCases.ExitGroup.QueueCopy.exitGroup_exiting src call nr ran
    intro t' got active
    simp [got, active] at gone
  · have nr : Engine.syscallNumber call.entry.context = 302 := BitVec.eq_of_toNat_eq n
    rw [nr] at ran
    exact .of_sub (sub_302 ran)

/-- `HandlerQueues` from the `write` case. -/
theorem handlerQueues_of (write : WriteOwner) : HandlerQueues := by
  intro h s w answers t r inv src old current call _ ran notFork
  refine ⟨handler_q inv src.machine current call ran notFork, fun pre => ?_⟩
  by_cases one : (Engine.syscallNumber call.entry.context).toNat = 1
  · have nr : Engine.syscallNumber call.entry.context = 1 := BitVec.eq_of_toNat_eq one
    exact write inv src old current call pre nr (nr ▸ ran)
  · exact owner_gate src call pre ran one

end ChildQueues

end ProvableZdr.Gate.Proof.KfSigkill
