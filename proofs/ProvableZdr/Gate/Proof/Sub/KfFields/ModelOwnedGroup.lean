import ProvableZdr.Gate.Proof.Sub.KfFields.ModelOwnedControl
import ProvableZdr.Gate.Proof.Sub.KfFields.CleanupStores
import ProvableZdr.Gate.Proof.Machine.ProcessExitGroup

namespace ProvableZdr.Gate.Proof.Sub.KfFields.OwnedGroup
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs Fields.File7 KernelFrame
open LinuxUser.Syscalls Procs Walk

private abbrev InitSpace (k : KernelData) := ∀ t, k.task? pid1 = some t → t.space = (⟨0⟩ : AddressSpaceId)
private abbrev Kept (tid : Tid) (k : KernelData) := ModelMappingOwned k ∧ (k.task? tid = none ∨ InitSpace k)

private theorem stage {c last : Context} {child tid task work clear out}
    (a : ExitGroupCall.Active child c.kernel) (old : Kept tid c.kernel) (off : tid ≠ pid1)
    (sel : c.kernel.current = some tid) (row : c.kernel.task? tid = some task) (ph : task.phase = .exiting work)
    (ran : (Exit.advance work clear).run c = .ok (out,last)) : Kept tid last.kernel := by
  have zero : InitSpace c.kernel := old.2.resolve_left (fun gone => Option.some_ne_none _ (row.symm.trans gone))
  cases st : work.stage with
  | cleanup =>
    obtain ⟨_,m,next,edit,holds,eq⟩ := CleanupStores.cleanup_raw a.handler.facts.waits sel row st .refl ran
    rw [eq]
    refine ⟨owned_modify (edit.owned old.1) _ _ (fun _ => rfl) ?_, .inr ?_⟩
    · intro t held
      rcases holds with cl | rel <;> simp_all [Task.holdsResources,Task.exitWork]
    · intro t got
      change (m.modifyTask tid _).task? pid1 = some t at got
      rw [Procs.task?_modifyTask,ite_eq_right off] at got
      have same {k m} (edit : MemoryFrame k m) : m.task? pid1 = k.task? pid1 := by cases edit; rfl
      exact zero t ((same edit.memory).symm.trans got)
  | release =>
    obtain ⟨_,ev,done_⟩ := exit_release_raw sel row st ran
    let base : KernelData := {c.kernel.modifyTask tid (fun t => {t with phase := .exiting {work with stage := .notify}}) with current := none}
    have fk : VM.NoKvm base := ⟨a.handler.noKvm.files,a.handler.noKvm.vms⟩
    have net : OnlyVsockSockets base := a.sockets
    have keep := release_spaces fk net done_
    have rel : ExitRelease c.kernel last.kernel tid task work :=
      ⟨_,base,ev,.refl,rfl,done_,keep,release_erases fk net done_⟩
    obtain ⟨init,atInit,_,alive,_⟩ := a.init.task
    refine ⟨rel.owned old.1 off row ⟨_,atInit,zero _ atInit,by simp [Task.holdsResources,alive]⟩, .inr ?_⟩
    intro t found
    have was : base.task? pid1 = some t := by simpa only [KernelData.task?, keep.tasks] using found
    change (c.kernel.modifyTask tid _).task? pid1 = some t at was
    rw [Procs.task?_modifyTask,ite_eq_right off] at was
    exact zero _ was
  | notify =>
    obtain ⟨_,status,reported,events,retired,finish⟩ := exit_notify_exact a.handler.facts off sel row st ran
    have changed : ExitNotify c.kernel last.kernel tid task := ⟨_, status, reported, .refl, retired,
      retired.finish_choices a.handler.facts a.init a.quiet a.handler.ready.actions off finish⟩
    exact ⟨owned_notify changed old.1 a.handler.facts.domain off row ph st,
      .inl (retired.finish_removed a.handler.facts a.init a.quiet a.handler.ready.actions off a.handler.empty finish).2⟩

private theorem stages {ctx last : Context} {tid child due clear v}
    (start : ExitGroupCall.State tid child {ctx.kernel with current := none}) (off : tid ≠ pid1)
    (owned : Kept tid ctx.kernel) (ran : (Exit.runStages tid due clear).run ctx = .ok (v,last)) :
    ExitGroupCall.State tid child {last.kernel with current := none} ∧ Kept tid last.kernel := by
  unfold Exit.runStages at ran
  try dsimp only at ran
  obtain ⟨_, _, looped, tail⟩ := run_bind_ok ran
  cases tail
  apply loop_kept (I := fun k => ExitGroupCall.State tid child {k with current := none} ∧ Kept tid k) _ _ _ ⟨start,owned⟩ looped
  intro due _ c l v inv body
  have body := Transfers.run_get_bind body
  try dsimp only at body
  split at body
  · rename_i work workAt
    split at body
    · obtain ⟨_, c1, set, rest⟩ := run_bind_ok body
      cases set
      obtain ⟨_, c2, advanced, tail⟩ := run_bind_ok rest
      cases tail
      cases hit : c.kernel.task? tid with
      | none => rw [hit] at workAt; cases workAt
      | some t =>
        have phase : t.phase = .exiting work := by
          rw [hit] at workAt
          change t.exitWork = some work at workAt
          unfold Task.exitWork at workAt
          split at workAt <;> cases workAt
          assumption
        obtain ⟨state,owned⟩ := inv
        cases state with
        | removed _ gone => exact (Option.some_ne_none _ (hit.symm.trans gone)).elim
        | active s =>
          have f := s.handler.facts.select (t := tid) (target := t) hit
            (fun _ _ h => by rw [phase] at h; cases h) (fun h => by rw [phase] at h; cases h) (by rw [phase]; rfl)
          let selected := s.selection (some tid) f
          refine ⟨selected.stage (ctx := {c with kernel := {c.kernel with current := some tid}})
            rfl hit phase off advanced, ?_⟩
          exact stage (c := {c with kernel := {c.kernel with current := some tid}}) selected owned off rfl hit phase advanced
    · cases body; exact inv
  · cases body; exact inv


private theorem group {ctx last : Context} {tid task status out child}
    (h : ExitGroupCall.Active child ctx.kernel) (old : ModelMappingOwned ctx.kernel) (zero : InitSpace ctx.kernel) (cur : ctx.kernel.current = some tid) (row : ctx.kernel.task? tid = some task)
    (off : tid ≠ pid1) (ran : (Exit.group status).run ctx = .ok (out,last)) :
    out = .exits ∧ ModelMappingOwned last.kernel := by
  unfold Exit.group at ran
  obtain ⟨caller, c1, getId, ran⟩ := run_bind_ok ran
  obtain ⟨eq1, selected⟩ := run_getCurrent getId
  rw [eq1] at ran
  clear eq1 c1 getId
  obtain rfl : tid = caller := Option.some.inj (cur.symm.trans selected)
  obtain ⟨running, c2, getTask, ran⟩ := run_bind_ok ran
  obtain ⟨eq2, hit⟩ := run_getCurrentTask getTask
  rw [eq2] at ran
  clear eq2 c2 getTask
  obtain rfl : task = running := by simpa [KernelData.currentTask?, cur, row] using hit
  have ran := Transfers.run_get_bind ran
  try dsimp only at ran
  obtain ⟨_, c3, checked, ran⟩ := run_bind_ok ran
  rw [Files.check_init_exit_eq] at checked
  cases allowed : task.process.requireNotGlobalInit ctx.kernel.hostFacts.nestedPidNamespace with
  | error err => rw [allowed] at checked; contradiction
  | ok permitted =>
    simp only [allowed, liftRequire] at checked
    cases checked
    obtain ⟨ids, c4, committed, ran⟩ := run_bind_ok ran
    have solo := (Files.commit_group_frame committed).1.trans (ExitGroupCall.members h.handler.facts.leaders row)
    have after := ExitGroupCall.commit h row off committed
    have rooted : Kept tid c4.kernel := by
      rw [Files.commit_group_eq] at committed
      simp only [StateT.run_bind, StateT.run_get, pure_bind] at committed
      cases chosen : ctx.kernel.process? task.process with
      | none => rw [chosen] at committed; contradiction
      | some g =>
        rw [chosen] at committed
        cases committed
        have diff : task.process ≠ .namespaceInit := fun eq => off
          (congrArg ProcessId.leaderTid ((h.handler.facts.leaders _ _ row).symm.trans eq))
        have kept := (privconst% ProvableZdr.Gate.Proof.Machine.ProcessExitCommit ProvableZdr.Gate.Proof.Procs.ExitGroupCall.initRows)
          off diff (ExitGroupCall.members h.handler.facts.leaders row) g (.exited (status.setWidth 8).toNat)
        exact ⟨owned_groupExit old _ _ _ _, .inr fun t found => zero t (kept.1.symm.trans found)⟩
    have ran := run_unless ran
    obtain ⟨yield, c5, asked, ran⟩ := run_bind_ok ran
    have same5 := Reads.yieldChoice asked
    split at ran
    · obtain ⟨_, _, set, finish⟩ := run_bind_ok ran
      cases set; cases finish
      exact ⟨rfl, same5 ▸ rooted.1⟩
    · have ran := Transfers.run_get_bind ran
      try dsimp only at ran
      obtain ⟨choice, c6, read, ran⟩ := run_bind_ok ran
      have same6 := Reads.lastHolder _ _ read
      have finish {clear : Option Bool} {f : Tid × Task → PUnit → SysM (ForInStep PUnit)}
          {c l : Context} {o : Outcome} (prior : ExitGroupCall.Active child {c.kernel with current := none})
          (kept : Kept tid c.kernel)
          (idle : ∀ x r, (x.fst != tid && ids.any fun m => m.fst == x.fst) = false →
            f x r = pure (ForInStep.yield PUnit.unit))
          (body : (do
            Exit.runStages tid [.cleanup, .release, .notify] clear
            forIn c5.kernel.tasks.toList PUnit.unit f
            pure Outcome.exits).run c = .ok (o, l)) :
          o = .exits ∧ ModelMappingOwned l.kernel := by
        obtain ⟨_, c7, staged, body⟩ := run_bind_ok body
        obtain ⟨_,preserve⟩ := stages (.active prior) off kept staged
        obtain ⟨_, c8, looped, tail⟩ := run_bind_ok body
        cases tail
        refine ⟨rfl, loop_kept (I := ModelMappingOwned) _ _
          (fun x _ c l v inv step => ?_) preserve.1 looped⟩
        have skip : (x.fst != tid && ids.any fun m => m.fst == x.fst) = false := by
          rw [solo]
          by_cases eq : x.1 = tid <;> simp [eq, Ne.symm]
        rw [idle x ⟨⟩ skip] at step
        cases step; exact inv
      obtain ⟨holder, admitted⟩ := choice
      try dsimp only at ran
      exact finish (same6 ▸ same5 ▸ after) (same6 ▸ same5 ▸ rooted)
        (fun x r off => by simp only [off, Bool.false_eq_true, ↓reduceIte]) ran

theorem dispatch {h s w tid answers r} (inv : Invariant installed h s w)
    (mi : MachineInv s) (old : ModelMappingOwned s.external) (call : KernelData.PendingSyscall s.external tid)
    (number : Engine.syscallNumber call.entry.context = 231)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) :
    ModelMappingOwned r.kernel := by
  obtain ⟨child,facts⟩ := mi.procs
  obtain ⟨current, found, phase⟩ := pendingSyscall_lookup call
  have off : tid ≠ pid1 := by
    rintro rfl
    obtain ⟨_, _, registers⟩ := mi.pid1Ctx.pending found phase
    have listed := registers.1.allowed
    rw [number] at listed
    exact absurd listed (by decide)
  rw [number] at ran
  let raw := Engine.syscallArguments call.entry.context
  let op := ExitGroup.execute (raw.arg1.setWidth 32)
  have which : catalog.lookup 231 = some (fun a => growingStacks (ExitGroup.execute (a.arg1.setWidth 32))) := rfl
  unfold Syscalls.execute at ran
  rw [which] at ran
  obtain ⟨last, accepted, kernel⟩ := runOutcome_ok ran
  unfold withDriverReleaseOnReturn at accepted
  obtain ⟨out, mid, body, tail⟩ := run_bind_ok accepted
  have prior : ExitGroupCall.Active child s.external := .of_machine mi facts
  have actual : out = .exits ∧ ModelMappingOwned mid.kernel := by
    apply stack_retries (body := op) (Q := fun o k => o = .exits ∧ ModelMappingOwned k) _ body
    intro c last out growth run
    have active := growth.induct_state prior (fun _ _ _ _ _ _ h => h.grow ..)
    refine group (task := call.task) active (grows_owned growth old) ?_
      (growth.quiet.current.trans current) ?_ off run
    · intro t row
      apply inv.endpoint.refined.machine.images.taskSpace t
      simpa only [KernelData.task?, growth.quiet.tasks] using row
    · simpa only [KernelData.task?, growth.quiet.tasks] using found
  obtain ⟨rfl,kept⟩ := actual
  obtain ⟨_,same⟩ := Prod.mk.inj (Except.ok.inj tail)
  rw [kernel, ← same]; exact kept

end ProvableZdr.Gate.Proof.Sub.KfFields.OwnedGroup
