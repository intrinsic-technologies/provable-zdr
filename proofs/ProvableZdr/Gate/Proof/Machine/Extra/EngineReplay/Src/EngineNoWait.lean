import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Exit
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Calls
import ProvableZdr.Gate.Proof.Machine.Extra

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
open LinuxUser.Syscalls LinuxUserProofs.VM
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserProofs LinuxUserProofs.EngineProjection

/-- The caller's exit-group syscall is pending when its packet is supplied. -/
theorem syscallHeldWaitNone {t : Task} {entry} (phase : t.phase = .syscall entry) :
    t.heldWait = none := by simp [Task.heldWait,phase]

/-- The wait copied by beginThread is empty at any fresh exit start of the engine.
This also covers a signal delivered by another task. -/
theorem engineHeldWaitAtExitStart {h j tid t} (src : SourceFacts h j)
    (safe : Llama2c.PrefixConfined engineElf) (image : EngineAt j tid)
    (found : j.external.task? tid = some t) (fresh : t.exitWork = none) :
    t.heldWait = none := by
  cases phase : t.phase <;> simp [Task.heldWait,phase]
  case blocked entry wait =>
    exact (src.extra.replay.noWaiting safe image.1 found image.2 entry (.inl ⟨wait,phase⟩)).elim
  case exiting work => simp [Task.exitWork,phase] at fresh

theorem beginThreadWaitOrigin (k : KernelData) (tid q : Tid) (task : Task) (status : ExitStatus)
    (entered : Bool) {work : Task.ExitWork}
    (found : ((Exit.beginThread k tid task status entered).task? q).bind Task.exitWork = some work) :
    (k.task? q).bind Task.exitWork = some work ∨ (tid = q ∧ work.wait = task.heldWait) := by
  unfold Exit.beginThread at found
  simp only [Id.run] at found
  split at found
  · exact .inl found
  · let mid := k.retargetSignals tid task (~~~task.blockedSignals)
    let store := match task.phase with | .starting _ addr => some addr | _ => none
    let queued : Task.ExitWork := ⟨status,.cleanup,store,task.heldWait,entered⟩
    let mark := fun (t : Task) => Rseq.clear {t with phase := .exiting queued, pendingSignals := []}
    have changed : ((mid.modifyTask tid mark).task? q).bind Task.exitWork = some work := by
      let marked := mid.modifyTask tid mark
      change ((if !marked.onlyLiveThread tid task.process then marked else marked.modifyProcess task.process
        (fun g => {g with groupExit := g.groupExit <|> some status})).task? q).bind Task.exitWork = _ at found
      split at found <;> exact found
    rw [LinuxUserProofs.task?_modifyTask] at changed
    by_cases eq : tid = q
    · subst q
      cases old : mid.task? tid with
      | none => simp [old] at changed
      | some t =>
        have same : queued = work := by simpa [old, mark, Rseq.clear, Task.exitWork] using changed
        exact .inr ⟨rfl,same ▸ rfl⟩
    · rw [ite_eq_right eq] at changed
      exact .inl (((privconst% ProvableZdr.Gate.Proof.ProcFrames ProvableZdr.Gate.Proof.retarget_exitWork) k tid q task _).symm.trans changed)

/-- A thread-group exit can only propagate an existing work item or copy the
target member's held wait, regardless of where the caller appears in the fold. -/
theorem groupExitWaitOrigin {k pid proc status members tid work}
    (found : ((startGroupExitMembers k pid proc status members).task? tid).bind Task.exitWork = some work) :
    (k.task? tid).bind Task.exitWork = some work ∨
      ∃ member, (tid,member) ∈ members ∧ work.wait = member.heldWait := by
  let requested := proc.groupExit.getD status
  have fold (xs : List (Tid × Task)) (mid : KernelData) :
      (((xs.foldl (fun v (id,t) => Exit.beginThread v id t requested false) mid).task? tid).bind Task.exitWork =
        some work) → (mid.task? tid).bind Task.exitWork = some work ∨
          ∃ member, (tid,member) ∈ xs ∧ work.wait = member.heldWait := by
    induction xs generalizing mid with
    | nil => exact Or.inl
    | cons x xs ih =>
      intro after
      obtain old | ⟨member,mem,same⟩ := ih _ after
      · obtain keep | ⟨id,wait⟩ := beginThreadWaitOrigin mid x.1 tid x.2 requested false old
        · exact .inl keep
        · exact .inr ⟨x.2,List.mem_cons_self .. |> (id ▸ ·),wait⟩
      · exact .inr ⟨member,List.mem_cons_of_mem _ mem,same⟩
  let prepared := {k with pendingExecs := k.pendingExecs.filter fun t _ => !(k.task? t).any (fun (member : Task) => member.process == pid)}
  let marked := prepared.modifyProcess pid fun p => {p with groupExit := some requested}
  exact fold members marked found

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
