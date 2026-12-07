import ProvableZdr.Gate.Proof.Machine.Extra.ReplySafeRunStages

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases.ExitGroup
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs Syscalls Procs Procs.ExitGroupCall

def externalUser (task : Task) (k : KernelData) : Bool :=
  k.tasks.toList.any fun (_, t) => t.process != task.process && t.holdsResources && t.space == task.space

private structure Begun (before after : KernelData) (tid : Tid) (t : Task) : Prop where
  tables : ReleaseTables after
  task : ∃ next work, after.task? tid = some next ∧ next.phase = .exiting work ∧
    next.process = t.process ∧ next.robustHead = t.robustHead ∧ work.childTidStore = none ∧ work.wait = none
  others : ∀ id, id ≠ tid → after.task? id = before.task? id

private theorem begun {k : KernelData} {tid t entry} (row : k.task? tid = some t)
    (phase : t.phase = .syscall entry) (solo : k.threadsInOrder t.process = [(tid,t)])
    (tables : ReleaseTables k) (p : Process) (status) :
    Begun k (VM.startGroupExitMembers k t.process p status (k.threadsInOrder t.process)) tid t := by
  let filtered := {k with pendingExecs := k.pendingExecs.filter fun key _ => !(k.task? key).any (fun (m : Task) => m.process == t.process)}
  let actual := p.groupExit.getD status
  let marked := filtered.modifyProcess t.process (fun g => {g with groupExit := some actual})
  have noWake := (privconst% LinuxUserProofs.VM.ExitStaged LinuxUserProofs.VM.retargetSignals_lone)
    (k := marked) (task := t) (t := tid) (member := t) (show marked.threadsInOrder t.process = _ from solo) (~~~t.blockedSignals)
  unfold VM.startGroupExitMembers
  rw [solo]
  change Begun k {Exit.beginThread marked tid t actual false with current := none} tid t
  simp only [Exit.beginThread,Id.run,Task.exitWork,phase,Option.isSome_none,Bool.false_eq_true,ite_false,noWake]
  have seen : marked.task? tid = some t := row
  split
  all_goals
    refine ⟨tables.frame rfl rfl rfl rfl,?_,?_⟩
    · change ∃ next work, (marked.modifyTask tid _).task? tid = some next ∧ _
      rw [LinuxUserProofs.task?_modifyTask,ite_eq_left rfl,seen]
      exact ⟨_,_,rfl,rfl,rfl,rfl,rfl,by simp [Task.heldWait,phase]⟩
    · intro id other
      change (marked.modifyTask tid _).task? id = k.task? id
      rw [LinuxUserProofs.task?_modifyTask,ite_eq_right (Ne.symm other)]
      rfl

/-- Committing the child group records exactly the original caller. Its task
keeps private ownership of its address space until its stages run. -/
theorem commitReady {ctx : Context} {tid t entry child} (status : ExitStatus)
    (a : Active child ctx.kernel) (tables : ReleaseTables ctx.kernel) (off : tid ≠ pid1)
    (row : ctx.kernel.task? tid = some t) (phase : t.phase = .syscall entry) (robust : t.robustHead = 0)
    (separate : ∀ id task, id ≠ tid → ctx.kernel.task? id = some task → task.space ≠ t.space) :
    ∃ last, ((privconst% LinuxUser.Syscalls.Exit LinuxUser.Syscalls.Exit.commitGroup) t.process status).run ctx =
      .ok ([(tid,t)],last) ∧ StageReady tid child last.kernel ∧ externalUser t last.kernel = false := by
  obtain ⟨proc,group⟩ := row_process a.handler.facts.tasks row
  have solo := members a.handler.facts.leaders row
  let actual := proc.groupExit.getD status
  let pending := ctx.kernel.pendingExecs.filter fun key _ =>
    !(ctx.kernel.task? key).any (fun (m : Task) => m.process == t.process)
  let filtered := {ctx.kernel with pendingExecs := pending}
  let marked := filtered.modifyProcess t.process fun g => {g with groupExit := some actual}
  let next := (ctx.kernel.threadsInOrder t.process).foldl (fun k (id,m) => Exit.beginThread k id m actual false) marked
  let last := {ctx with kernel := next}
  have ran : ((privconst% LinuxUser.Syscalls.Exit LinuxUser.Syscalls.Exit.commitGroup) t.process status).run ctx =
      .ok ([(tid,t)],last) := by
    rw [Files.commit_group_eq]
    simp only [StateT.run_bind,StateT.run_get,pure_bind,group]
    rw [← solo]; rfl
  have active := commit a row off ran
  have formed := begun row phase solo tables proc status
  obtain ⟨now,w,atTid,ex,groupEq,headEq,store,wait⟩ := formed.task
  refine ⟨last,ran,.live active (formed.tables.frame rfl rfl rfl rfl) atTid ex (headEq.trans robust) store wait,?_⟩
  apply List.any_eq_false.mpr
  rintro ⟨id,other⟩ mem
  have hit : next.task? id = some other := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp mem
  by_cases same : id = tid
  · subst id
    obtain rfl : now = other := Option.some.inj (atTid.symm.trans hit)
    simp [groupEq]
  · have old := (formed.others _ same).symm.trans hit
    simp [separate id other same old]

end ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases.ExitGroup
