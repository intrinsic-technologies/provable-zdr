import ProvableZdr.Gate.Proof.Machine.KernelFrame.Storage
import LinuxUserProofs.VM.ExitStaged

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUserProofs.VM LinuxUser.Syscalls

/-- A synchronous trap, a return to user mode, and a pending syscall can each
enter a group exit directly. None carries a waiter or a startup store. -/
def FatalSource (phase : Task.Phase) : Prop :=
  phase = .user ∨ (∃ trap, phase = .trapped trap) ∨ ∃ entry, phase = .syscall entry

/-- The sole running member is marked for cleanup regardless of pending signals.
Retargeting cannot queue them to another thread. -/
theorem soloGroupStart {k : KernelData} {tid task proc} (found : k.task? tid = some task)
    (one : k.tasks.toList = [(tid,task)]) (phase : FatalSource task.phase)
    (group : k.process? task.process = some proc) (status : ExitStatus) :
    let q := startGroupExit k tid task proc status
    let marked := {task with
      phase := .exiting (stagedWork proc status .enter)
      pendingSignals := [], rseq := none, rseqNotify := false}
    q.task? tid = some marked ∧ q.tasks.toList = [(tid,marked)] ∧
      q.process? task.process = some {proc with groupExit := some (proc.groupExit.getD status)} := by
  intro q marked
  let w := stagedWork proc status .enter
  let prepared := {k with pendingExecs := k.pendingExecs.filter fun t _ =>
    !((k.task? t).any fun (a : Task) => a.process == task.process)}
  let g := prepared.modifyProcess task.process fun p => {p with groupExit := some (proc.groupExit.getD status)}
  let f := fun (t : Task) => {t with phase := .exiting w, pendingSignals := [], rseq := none, rseqNotify := false}
  let m := g.modifyTask tid f
  have members : g.threadsInOrder task.process = [(tid,task)] := by
    change ((k.tasks.toList.filter _).mergeSort _) = _
    simp [one]
  have list : m.tasks.toList = [(tid,marked)] :=
    (privconst% LinuxUserProofs.VM.ExitStaged LinuxUserProofs.VM.aloneModify) g tid task f found one
  have only : m.onlyLiveThread tid task.process = true := by simp [KernelData.onlyLiveThread,list]
  have eq : q = {m.modifyProcess task.process (fun p =>
      {p with groupExit := p.groupExit <|> some (proc.groupExit.getD status)}) with current := none} := by
    change {Exit.beginThread g tid task (proc.groupExit.getD status) false with current := none} = _
    have same := (privconst% LinuxUserProofs.VM.ExitStaged LinuxUserProofs.VM.retargetSignals_lone) members (~~~task.blockedSignals)
    rcases phase with ph | ⟨_,ph⟩ | ⟨_,ph⟩
    all_goals
      simp only [Exit.beginThread,Task.exitWork,ph,same,Task.heldWait,Option.isSome_none,Bool.false_eq_true,ite_false,Id.run,pure]
      change {(if !m.onlyLiveThread tid task.process then m else _) with current := none} = _
      erw [only]
      rfl
  rw [eq]
  refine ⟨?_,list,?_⟩
  · change (g.modifyTask tid f).task? tid = _
    rw [task?_modifyTask,ite_eq_left rfl,show g.task? tid = some task from found]
    rfl
  · change (m.modifyProcess _ _).process? task.process = _
    rw [Procs.process?_modifyProcess,ite_eq_left rfl]
    change (g.process? task.process).map _ = _
    simp [g,Procs.process?_modifyProcess,show prepared.process? task.process = some proc from group]

/-- The inline fatal branch runs all three exit stages when the only member
has already started and has no robust list or clear-child-TID address. -/
theorem soloInlineStages {k : KernelData} {tid task proc} (status : ExitStatus)
    (group : k.process? task.process = some proc) (members : k.threadsInOrder task.process = [(tid,task)])
    (phase : FatalSource task.phase) (robust : task.robustHead = 0) (clear : task.clearChildTid = 0)
    (ordinary : task.process ≠ .namespaceInit) (size : (startGroupExit k tid task proc status).tasks.size = 1) :
    (Exit.fatal task.process status).run ⟨k,[],[],none,{}⟩ =
      ((Exit.runStages tid).run ⟨startGroupExit k tid task proc status,[],[],none,{}⟩).map
        (fun out => (.exits,out.2)) := by
  have permitted : task.process.requireNotGlobalInit k.hostFacts.nestedPidNamespace = .ok () := by
    simp [ProcessId.requireNotGlobalInit,ordinary]
  simp only [Exit.fatal,bind,StateT.bind,get,getThe,MonadStateOf.get,StateT.get,pure,StateT.run,Except.bind,Except.pure]
  conv => lhs; arg 2; whnf
  generalize h : ProcessId.requireNotGlobalInit _ _ = res
  rw [permitted] at h
  subst res
  conv => lhs; arg 2; whnf
  dsimp only
  conv => lhs; arg 2; whnf
  simp only [group,members,modifyKernel,setKernel,bind,StateT.bind,get,getThe,MonadStateOf.get,StateT.get,
    pure,StateT.pure,Except.bind,Except.pure,modify,modifyGet,MonadStateOf.modifyGet,StateT.modifyGet]
  split
  · simp only [List.forIn_cons,List.forIn_nil,bind,StateT.bind,pure,StateT.pure,Except.bind,Except.pure]
    cases ran : (Exit.runStages tid).run ⟨startGroupExit k tid task proc status,[],[],none,{}⟩ with
    | error stop => dsimp only [StateT.run] at ran; erw [ran]; rfl
    | ok pair => obtain ⟨_,ctx⟩ := pair; dsimp only [StateT.run] at ran; erw [ran]; rfl
  · rename_i deferred
    apply False.elim
    apply deferred
    change ([(tid,task)].length == (startGroupExit k tid task proc status).tasks.size &&
      [(tid,task)].all (fun (_,t) => t.robustHead == 0 && t.clearChildTid == 0 &&
        !(t.phase matches .starting ..))) = true
    rcases phase with ph | ⟨_,ph⟩ | ⟨_,ph⟩ <;> simp [size,robust,clear,ph]

end ProvableZdr.Gate.Proof.Extra.EngineReplay
