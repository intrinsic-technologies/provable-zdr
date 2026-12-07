import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.ParentKillGroupKernel
import ProvableZdr.Gate.Proof.Machine.Extra.ExitGroupFrame
import ProvableZdr.Gate.Proof.Machine.KernelFrame.DescriptorLifetime
import ProvableZdr.Gate.Proof.Sub.KfSigkill.ReplyCurrentExitGroup

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.ExitCommit
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUser.Syscalls LinuxUserProofs Walk Procs KfSigkill
open Extra.ExitGroupFrame

private theorem changeWork {k : KernelData} {tid : Tid} {w : Task.ExitWork}
    (old : ChildExitCommitments k) (code : groupExitOf k tid = some w.status) :
    ChildExitCommitments {k.modifyTask tid (fun t => {t with phase := .exiting w}) with current := none} := by
  intro q next child hit
  change ((k.modifyTask tid _).task? q).bind Task.exitWork = some next at hit
  change groupExitOf k q = some next.status
  rw [Procs.task?_modifyTask] at hit
  split at hit
  · subst q
    cases h : k.task? tid <;> simp [h,Task.exitWork] at hit
    exact hit ▸ code
  · exact old child hit

private theorem cleanup {ctx last : Context} {v : Outcome} {work : Task.ExitWork}
    {clear : Option Bool} {tid : Tid} {task : Task} {child}
    (prior : Facts ctx.kernel child) (old : ChildExitCommitments ctx.kernel) (off : tid ≠ pid1)
    (selected : ctx.kernel.current = some tid) (owner : ctx.kernel.task? tid = some task)
    (phase : task.phase = .exiting work)
    (stage : work.stage = .cleanup) (raw : (Exit.advance work clear).run ctx = .ok (v, last)) :
    ChildExitCommitments last.kernel := by
  have was := old off (work := work) (by rw [owner]; simp [Task.exitWork,phase])
  have refresh : ((ctx.kernel.process? task.process).bind Process.groupExit).getD work.status = work.status := by
    rw [prior.leaders tid task owner]
    change (groupExitOf ctx.kernel tid).getD work.status = _
    rw [was]; rfl
  have memory {k} {next : Task.ExitWork} (edits : MemoryFrame ctx.kernel k)
      (status : next.status = work.status) :
      ChildExitCommitments {k.modifyTask tid (fun t => {t with phase := .exiting next}) with current := none} := by
    cases edits
    exact changeWork (old.setter (.of_tables rfl rfl)) (status.symm ▸ was)
  unfold Exit.advance at raw
  obtain ⟨caller, _, getId, raw⟩ := run_bind_ok raw
  obtain ⟨rfl, idEq⟩ := run_getCurrent getId
  obtain rfl : tid = caller := Option.some.inj (selected.symm.trans idEq)
  obtain ⟨t, _, getTask, raw⟩ := run_bind_ok raw
  obtain ⟨rfl, row⟩ := run_getCurrentTask getTask
  obtain rfl : task = t := by simpa only [KernelData.currentTask?, selected, Option.bind_some, owner,
    Option.some.injEq] using row
  have raw := Transfers.run_get_bind raw
  rw [stage] at raw
  dsimp only at raw
  cases store : work.childTidStore with
  | some address =>
    rw [store] at raw
    obtain ⟨_, mid, copied, raw⟩ := run_bind_ok raw
    obtain ⟨_, _, changeRow, finish⟩ := run_bind_ok raw
    cases changeRow; cases finish
    exact memory (MemoryFrame.scalar (n := 4) copied) rfl
  | none =>
    rw [store] at raw
    dsimp only at raw
    split at raw
    · obtain ⟨_, _, changeRow, finish⟩ := run_bind_ok raw
      cases changeRow; cases finish
      exact memory (.refl _) refresh
    · obtain ⟨_, mid, cleaned, raw⟩ := run_bind_ok raw
      obtain ⟨_, _, changeRow, finish⟩ := run_bind_ok raw
      cases changeRow; cases finish
      exact memory (MemoryFrame.of_stores (MemoryFrame.exitCleanup_edits prior.waits cleaned)) rfl

theorem stage : PreservesStage ChildExitCommitments := by
  intro child c last id task work clear out a old off cur row ph ran
  have prior : ChildExitCommitments c.kernel := old
  change ChildExitCommitments last.kernel
  cases st : work.stage with
  | cleanup => exact cleanup a.handler.facts prior off cur row ph st ran
  | release =>
    obtain ⟨_,_,_,tasks,groups⟩ := exit_release_body a.handler a.sockets cur row ph st ran
    have code := prior off (work := work) (by rw [row]; simp [Task.exitWork,ph])
    have moved : ChildExitCommitments (VM.finishExitStage c.kernel id work .notify) :=
      changeWork prior (w := {work with stage := .notify}) code
    exact moved.setter (.of_tables tasks groups)
  | notify =>
    obtain ⟨_,status,reported,events,retired,finish⟩ := exit_notify_exact a.handler.facts off cur row st ran
    obtain ⟨after,gone⟩ := retired.finish_removed a.handler.facts a.init a.quiet a.handler.ready.actions off a.handler.empty finish
    intro q next child hit
    obtain ⟨t,now,_⟩ := Option.bind_eq_some_iff.mp hit
    obtain rfl := (privconst% ProvableZdr.Gate.Proof.Machine.KernelFrame.DescriptorLifetime
      ProvableZdr.Gate.Proof.KernelFrame.only_child) a.handler.facts.domain after.domain off row child now
    rw [gone] at now
    contradiction

theorem exitReply {s u : KernelState} {answers r es tid task work}
    (mi : MachineInv s) (old : ChildExitCommitments s.external) (cur : s.external.current = some tid)
    (row : s.external.task? tid = some task) (ph : task.phase = .exiting work)
    (ran : runOutcome s.external answers (advanceExit work) (Engine.cpuInfo P) = .ok r)
    (done_ : Engine.completeSyscall P s tid r = .next u es) : ChildExitCommitments u.external := by
  obtain ⟨child,facts⟩ := mi.procs
  have active : ExitGroupCall.Active child s.external := .of_machine mi facts
  have off : tid ≠ pid1 := by
    rintro rfl
    have good := (mi.pid1.settled task row).phase
    rw [ph] at good; exact good
  obtain ⟨last,body,eq⟩ := runOutcome_ok ran
  have result : r.outcome = .exits ∧ ChildExitCommitments last.kernel := by
    apply KernelFrame.stack_retries (Q := fun v k => v = .exits ∧ ChildExitCommitments k) _ body
    intro c l out growth step
    have a := growth.induct_state active (fun _ _ _ _ _ _ h => h.grow ..)
    have sel := growth.quiet.current.trans cur
    have owner : c.kernel.task? tid = some task := by simpa only [KernelData.task?,growth.quiet.tasks] using row
    have held := old.setter (.of_tables growth.quiet.tasks growth.quiet.processes)
    refine ⟨?_,stage a held off sel owner ph step⟩
    cases st : work.stage with
    | cleanup => exact (exit_cleanup_body a.handler.facts sel owner st step).1
    | release => exact (exit_release_body a.handler a.sockets sel owner ph st step).1
    | notify => exact (exit_notify_exact a.handler.facts off sel owner st step).1
  rw [(completeSyscall_exits result.1 done_).1,eq]
  exact result.2

theorem exitGroup {s : KernelState} {answers r tid} (mi : MachineInv s)
    (old : ChildExitCommitments s.external) (call : KernelData.PendingSyscall s.external tid)
    (nr : Engine.syscallNumber call.entry.context = 231)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) :
    ChildExitCommitments r.kernel := by
  obtain ⟨child,facts⟩ := mi.procs
  have prior : ExitGroupCall.Active child s.external := .of_machine mi facts
  obtain ⟨cur,row,_⟩ := pendingSyscall_lookup call
  have off := (privconst% ProvableZdr.Gate.Proof.Machine.KernelFrame.DescriptorLifetime
    ProvableZdr.Gate.Proof.KernelFrame.nonparent) mi call (.inr nr)
  rw [nr] at ran
  refine (dispatch_rel (R := ChildExitCommitments) (post := fun _ => True)
    (handler := fun raw => growingStacks (ExitGroup.execute (raw.arg1.setWidth 32))) rfl ?_ ?_ ran).1
  · intro last out body
    refine ⟨?_,trivial⟩
    apply KernelFrame.stack_retries (Q := fun _ k => ChildExitCommitments k) _ body
    intro c l v growth step
    have active := growth.induct_state prior (fun _ _ _ _ _ _ h => h.grow ..)
    exact (groupWithLookup (Q := ChildExitCommitments) stage
      (fun {_ k _ _} a held _ _ _ code found => ChildExitCommitments.stage (k := k) held a.handler.facts.leaders found code)
      active (old.setter (.of_tables growth.quiet.tasks growth.quiet.processes)) (growth.quiet.current.trans cur)
      (by simpa only [KernelData.task?,growth.quiet.tasks] using row) off step).2
  · intro mid u held quiet
    exact held.setter (.of_tables quiet.tasks quiet.processes)

end ProvableZdr.Gate.Proof.Extra.EngineReplay.ExitCommit
