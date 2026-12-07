import ProvableZdr.Gate.Proof.Machine.Extra.ReplySafeCases
import ProvableZdr.Gate.Proof.Machine.Extra.ExitReply
import ProvableZdr.Gate.Proof.Machine.ProcessExitGroup

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases.ExitGroup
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

theorem exitGroupCompleted : Completed 231 := by
  intro h s w tid answers r inv src call pending turn number ran ready nonrestore needs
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
  obtain ⟨rfl,idle,row⟩ := retry_exit (body := op) (ctx := ⟨s.external,answers,[],none,Engine.cpuInfo P⟩)
    (P := fun k => Active child k ∧ k.current = some tid ∧ k.task? tid = some call.task)
    (Q := fun o k => o = .exits ∧ Exiting tid k)
    (fun k id addr n perm kind hold => ⟨hold.1.grow id addr n perm kind,by unfold StackGrowth.grow; split <;> exact hold.2⟩)
    (fun hold one => groupExiting hold.1 hold.2.1 hold.2.2 phase off one)
    ⟨Active.of_machine src.machine facts,current,found⟩ body
  obtain ⟨outcome,midEq⟩ := Prod.mk.inj (Except.ok.inj tail)
  apply (needs _).elim
  simp [replySafe.Direct,outcome.symm,kernel,← midEq,row,idle]

end ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases.ExitGroup
