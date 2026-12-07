import LinuxUserProofs.VM.ExitStaged
import ProvableZdr.Gate.TraceProofs.DecisionReplay
import ProvableZdr.Gate.Proof.Files.SocketClose
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.SoloAdmitted
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.SoloControl
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.SoloGroupExit
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.SoloOpen
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.SoloProcess
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.SoloReturn
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.SoloTransfer

/-! Copied: public copies of the `private` theorems the solo exit chain uses, each with its source's
statement, proof and `open` lines, so no module of the chain names a private constant. -/

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.Copies

section ExitStaged
/-! Copy of private theorems in `LinuxUserProofs.VM.ExitStaged`. -/
open X86Proofs X86Proofs.VM
open LinuxUser LinuxUser.Syscalls
open LinuxUserProofs LinuxUserProofs.VM

theorem aloneModify (k : KernelData) (tid : Tid) (task : Task) (f : Task → Task)
    (found : k.task? tid = some task) (alone : k.tasks.toList = [(tid, task)]) :
    (k.modifyTask tid f).tasks.toList = [(tid, f task)] := by
  have length : (k.modifyTask tid f).tasks.toList.length = 1 := by
    rw [Std.TreeMap.length_toList]
    change (k.tasks.modify tid f).size = 1
    rw [Std.TreeMap.size_modify, ← Std.TreeMap.length_toList, alone]
    rfl
  have selected : (k.modifyTask tid f).task? tid = some (f task) := by
    rw [task?_modifyTask]
    simp [found]
  have member := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr selected
  obtain ⟨pair, list⟩ := List.length_eq_one_iff.mp length
  rw [list, List.mem_singleton] at member
  rw [list, member]

def ProcessKept (p p' : LinuxUser.Process) : Prop :=
  p'.parentThread = p.parentThread ∧ p'.externalParent = p.externalParent ∧
    p'.groupExit = p.groupExit ∧ p'.leaderExitStatus = p.leaderExitStatus

def ProcessesKept (k k' : KernelData) : Prop :=
  ∀ q, ∃ f : LinuxUser.Process → LinuxUser.Process, (∀ p, ProcessKept p (f p)) ∧
    k'.process? q = (k.process? q).map f

theorem ProcessesKept.of_eq {k k' : KernelData} (h : k'.processes = k.processes) :
    ProcessesKept k k' := fun q =>
  ⟨id, fun _ => ⟨rfl, rfl, rfl, rfl⟩, by simp [KernelData.process?, h]⟩

theorem ProcessesKept.trans {k k' k'' : KernelData} (h : ProcessesKept k k')
    (h' : ProcessesKept k' k'') : ProcessesKept k k'' := by
  intro q
  obtain ⟨f, hf, hq⟩ := h q
  obtain ⟨g, hg, hq'⟩ := h' q
  refine ⟨g ∘ f, fun p => ?_, by rw [hq', hq, Option.map_map]⟩
  obtain ⟨a, b, c, d⟩ := hf p
  obtain ⟨a', b', c', d'⟩ := hg (f p)
  exact ⟨a'.trans a, b'.trans b, c'.trans c, d'.trans d⟩

theorem pidCompare_eq (a b : ProcessId) : compare a b = .eq ↔ a = b := by
  cases a; cases b
  simp only [compare, instOrdProcessId.ord, ProcessId.mk.injEq, Ordering.then_eq_eq, and_true]
  exact compareOfLessAndEq_eq_eq Nat.le_refl Nat.not_le

theorem process?_modify (k : KernelData) (pid q : ProcessId)
    (f : LinuxUser.Process → LinuxUser.Process) :
    (k.modifyProcess pid f).process? q = if pid = q then (k.process? pid).map f else k.process? q := by
  simp only [KernelData.modifyProcess, KernelData.process?, Std.TreeMap.get?_eq_getElem?,
    Std.TreeMap.getElem?_modify, pidCompare_eq]

theorem ProcessesKept.modifyProcess (k : KernelData) (pid : ProcessId)
    (g : LinuxUser.Process → LinuxUser.Process) (hg : ∀ p, ProcessKept p (g p)) :
    ProcessesKept k (k.modifyProcess pid g) := by
  intro q
  rw [process?_modify]
  split
  · rename_i same
    subst same
    exact ⟨g, hg, rfl⟩
  · exact ⟨id, fun _ => ⟨rfl, rfl, rfl, rfl⟩, by simp⟩

theorem ProcessesKept.retire (k : KernelData) (tid : Tid) (pid : ProcessId) :
    ProcessesKept k (retireExitTask k tid pid) := by
  have signal : ProcessesKept k (k.retireSignalTarget pid tid) := by
    unfold KernelData.retireSignalTarget
    split
    · exact .of_eq rfl
    · exact .modifyProcess _ _ _ fun _ => ⟨rfl, rfl, rfl, rfl⟩
  have leader (k' : KernelData) : ProcessesKept k' (k'.rememberLeader pid) := by
    unfold KernelData.rememberLeader
    simp only [Id.run]
    split
    · exact .modifyProcess _ _ _ fun _ => ⟨rfl, rfl, rfl, rfl⟩
    · exact .of_eq rfl
  unfold retireExitTask
  split
  · exact (signal.trans (leader _)).trans (.of_eq rfl)
  · exact signal.trans (.of_eq rfl)

theorem retired_empty (k : KernelData) (tid : Tid) (task : Task)
    (found : k.task? tid = some task) (alone : k.tasks.toList = [(tid, task)]) :
    (retireExitTask k tid task.process).tasks.toList = [] := by
  have signalTasks : (k.retireSignalTarget task.process tid).tasks = k.tasks := by
    unfold KernelData.retireSignalTarget
    split <;> rfl
  have leaderTasks (state : KernelData) : (state.rememberLeader task.process).tasks = state.tasks := by
    unfold KernelData.rememberLeader
    split <;> rfl
  have erased : (retireExitTask k tid task.process).tasks = k.tasks.erase tid := by
    unfold retireExitTask
    split <;> simp only [leaderTasks, signalTasks]
  have size : k.tasks.size = 1 := by
    rw [← Std.TreeMap.length_toList, alone]
    rfl
  have present : k.tasks.contains tid = true := by
    apply Std.TreeMap.contains_iff_mem.mpr
    exact Std.TreeMap.mem_iff_isSome_getElem?.mpr (Option.isSome_of_eq_some found)
  apply List.isEmpty_iff.mp
  rw [Std.TreeMap.isEmpty_toList, erased]
  simp [size, present]

end ExitStaged

section DecisionReplay
/-! Copy of private theorems in `ProvableZdr.Gate.TraceProofs.DecisionReplay`. -/
open LinuxUser ProvableZdr.Gate.Proof
open ProvableZdr.Spec ProvableZdr.Spec.Gate ProvableZdr.Gate.FrameProofs

theorem append_edges {s mid u : KernelState} {xs ys : List Edge}
    (a : AdmittedEdges s xs mid) (b : AdmittedEdges mid ys u) : AdmittedEdges s (xs ++ ys) u := by
  induction xs generalizing s with
  | nil => subst mid; exact b
  | cons e xs ih => exact ⟨a.1,a.2.1,ih a.2.2⟩

end DecisionReplay

section SocketClose
/-! Copy of private theorems in `ProvableZdr.Gate.Proof.Files.SocketClose`. -/
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files LinuxUserProofs.VM
open ProvableZdr.Gate.Proof.Files

theorem close_effect_release {k t tab fd effect es}
    (ran : Close.effectE k t (table := tab) fd .complete = .ok (effect,es)) :
    ∃ next, effect = .returning 0 next ∧
      (k.modifyFileTable t.fileTable (·.erase fd.descriptor)).releaseOpenFileCheckedE
        fd.entry.openFileId = .ok (next,es) := by
  unfold Close.effectE at ran
  dsimp only at ran
  cases released : (k.modifyFileTable t.fileTable (·.erase fd.descriptor)).releaseOpenFileCheckedE fd.entry.openFileId with
  | error err => rw [released] at ran; contradiction
  | ok pair =>
    obtain ⟨next,out⟩ := pair
    rw [released] at ran
    cases ran
    exact ⟨_,rfl,rfl⟩

end SocketClose

section SoloAdmitted
/-! Copy of private theorems in `ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.SoloAdmitted`. -/
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserProofs LinuxUserProofs.EngineProjection LinuxUser.Syscalls

theorem soloNumbers {nr : BitVec 64} {raw : RawArguments} (ok : Llama2c.argsOk nr.toNat raw = true) :
    (nr = 0 ∨ nr = 19) ∨ (nr = 1 ∨ nr = 20) ∨ nr = 231 ∨
      nr = 2 ∨ nr = 3 ∨ nr = 16 ∨ (nr = 158 ∧ raw.arg1.setWidth 32 = ArchPrctl.ARCH_SET_FS) ∨
      nr = 8 ∨ nr = 9 ∨ nr = 10 ∨ nr = 11 ∨ nr = 12 ∨ nr = 218 := by
  have listed := allowed_of_args ok
  change nr.toNat ∈ [0,1,2,3,8,9,10,11,12,16,19,20,158,218,231] at listed
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  have fs (h : nr.toNat = 158) : raw.arg1.setWidth 32 = ArchPrctl.ARCH_SET_FS := by
    rw [h] at ok
    change (raw.arg1 == Llama2c.ARCH_SET_FS) = true at ok
    rw [beq_iff_eq.mp ok]; rfl
  rcases listed with n | n | n | n | n | n | n | n | n | n | n | n | n | n | n
  all_goals
    have eq := congrArg (BitVec.ofNat 64) n
    simp only [BitVec.ofNat_toNat,BitVec.setWidth_eq] at eq
    rw [eq]
    first | (have option := fs n; simp [option]) | simp

end SoloAdmitted

section SoloControl
/-! Copy of private theorems in `ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.SoloControl`. -/
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserProofs LinuxUser.Syscalls

theorem soloIoctlBody {tid} (args : Ioctl.Arguments) {ctx last : Context} {out}
    (current : ctx.kernel.current = some tid) (files : SoloFileRows tid ctx.kernel)
    (ran : (Ioctl.execute args).run ctx = .ok (out,last)) :
    last.kernel = ctx.kernel ∧ ∃ v, out = .returns v := by
  unfold Ioctl.execute at ran
  have tail := Transfers.run_get_bind ran
  dsimp only at tail
  obtain ⟨table,c1,tableRan,tail⟩ := run_bind_ok tail
  obtain ⟨rfl,found⟩ := Transfers.run_getFileTable tableRan
  obtain ⟨d,c2,look,tail⟩ := run_bind_ok tail
  have kept := Walk.Reads.descriptor _ _ _ look
  cases d with
  | none => cases tail; exact ⟨kept,_,rfl⟩
  | some d =>
    simp only [KernelData.currentFileTable?,KernelData.currentTask?,current,Option.bind_some,
      Option.bind_eq_some_iff] at found
    obtain ⟨task,row,tableAt⟩ := found
    have target := files row tableAt d.descriptorPresent d.openFilePresent
    dsimp only at tail
    -- lean-x86: `Ioctl.execute` goes straight to `FileOperations.ioctl`, which checks
    -- `O_PATH` per target.
    unfold LinuxUser.Syscalls.Files.FileOperations.ioctl at tail
    rcases target with ⟨p,h⟩ | ⟨i,h⟩ <;> simp only [h] at tail <;>
      split at tail <;> cases tail <;> exact ⟨kept,_,rfl⟩

end SoloControl

section SoloGroupExit
/-! Copy of private theorems in `ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.SoloGroupExit`. -/
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserProofs LinuxUserProofs.VM LinuxUser.Syscalls

local macro "commitGroup%" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `LinuxUser.Syscalls.Exit `LinuxUser.Syscalls.Exit.commitGroup))

theorem soloCommit {tid pid status} :
    Files.WriteActions.KernelKeeps (SoloRaw tid)
      (commitGroup% pid status) := by
  intro ctx last members h ran
  have departs := (Departs.commitGroup ran).2
  have files : SoloNonSocket tid last.kernel := by
    intro t tab fd slot opened row atTab desc hit n
    obtain ⟨before,prior,task⟩ := departs.tasks _ _ row
    obtain ⟨oldTab,table,«slots»⟩ := departs.tables t.fileTable tab atTab
    obtain ⟨f,earlier,_,kept⟩ := departs.files.opened _ _ hit
    have plain := h.2 prior (task.2.1 ▸ table) («slots» _ _ desc) earlier
    rcases kept with eq | ⟨_,_,eq,_⟩ | ⟨_,_,eq,_⟩ | ⟨_,_,eq,_⟩
    · exact eq ▸ plain n
    all_goals simp [eq]
  have act := (Files.MetaWalk.Action.commitGroup pid status ran).actions h.1.2.2
  refine ⟨⟨?_,?_,act⟩,files⟩
  all_goals
    rw [Files.commit_group_eq] at ran
    simp only [StateT.run_bind,StateT.run_get,pure_bind] at ran
    cases chosen : ctx.kernel.process? pid with
    | none => rw [chosen] at ran; contradiction
    | some group =>
      rw [chosen] at ran
      cases ran
      let ms := ctx.kernel.threadsInOrder pid
      first
      | (let held := h.1.1.staged pid group status ms; exact ⟨held.owner,held.group⟩)
      | (apply h.1.2.1.staged pid group status ms
         intro p listed
         simp only [ms,KernelData.threadsInOrder,List.mem_mergeSort,List.mem_filter] at listed
         have mode := h.1.2.1 p.1 p.2 (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp listed.1)
         cases ph : p.2.phase <;> simp only [SoloMode,ph] at mode <;> simp [Task.heldWait,ph,mode] <;> contradiction)

end SoloGroupExit

section SoloOpen
/-! Copy of private theorems in `ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.SoloOpen`. -/
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls LinuxUser.Syscalls.Files

theorem install {tid k} (h : SoloRaw tid k) (tab fd) (f : OpenFile) (closeOnExec)
    (plain : ∀ id, f.target ≠ .socket id) : SoloRaw tid (k.installOpenFile tab fd f closeOnExec) := by
  refine ⟨⟨⟨h.1.1.owner,h.1.1.group⟩,h.1.2.1,h.1.2.2⟩,?_⟩
  intro task table n slot opened row atTab desc hit
  let entry : DescriptorEntry := ⟨k.freshOpenFile,closeOnExec⟩
  change (k.openFiles.openFiles.insert k.freshOpenFile f)[slot.openFileId]? = some opened at hit
  rw [Std.TreeMap.getElem?_insert] at hit
  split at hit
  · cases hit; exact plain
  · rename_i prior
    change (k.modifyFileTable tab (·.insert fd entry)).fileTable? task.fileTable = some table at atTab
    rw [fileTable?_modifyFileTable] at atTab
    split at atTab
    · rename_i same
      obtain ⟨old,lookup,rfl⟩ := Option.map_eq_some_iff.mp atTab
      rw [descriptors_insert] at desc
      split at desc
      · have eq := Option.some.inj desc
        rw [←eq] at prior
        exact (prior (by simp [entry])).elim
      · exact h.2 row (same ▸ lookup) desc hit
    · exact h.2 row atTab desc hit

theorem opened {tid k rs req} (h : SoloRaw tid k) (choice : Open.Choice k rs req) :
    SoloRaw tid (Open.effect k rs req choice).kernel := by
  cases choice with
  | openedExisting _ _ _ file md _ _ target next got =>
    obtain ⟨eq,kind⟩ := Opens.opened_source got
    subst next
    refine install ?_ _ _ _ _ ?_
    · run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
        `LinuxUser.Syscalls.Files.Open `LinuxUser.Syscalls.Files.Open.truncateOnOpen))))
      split
      · exact h.quiet (Opens.Quiet.truncate ..)
      · exact h
    · rcases kind with eq | ⟨driver,eq⟩ <;> simp [eq]
  | created =>
    refine install ?_ _ _ _ _ ?_
    · exact h.quiet Quiet.same
    · simp
  | failed err why =>
    cases why <;> first | exact h | exact h.quiet Quiet.same | skip
    rename_i state
    cases state <;> first | exact h | exact h.quiet (Opens.Quiet.truncateContents ..)

end SoloOpen

section SoloProcess
/-! Copy of private theorems in `ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.SoloProcess`. -/
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserProofs

theorem soloActionsAtLaunch {loaded tid launch lim body sys user ports}
    (stand : Llama2c.LaunchFor engineElf loaded tid launch lim body sys user ports) :
    Files.defaultActions loaded.external := by
  obtain ⟨exe,choice,_,_,built⟩ := stand.loaded
  obtain ⟨interpreter,eq⟩ := VM.load_eq_build exe _ launch choice tid built
  rw [eq]
  intro id proc found signal
  change ((∅ : Std.TreeMap ProcessId Process).insert tid.toProcessId _)[id]? = some proc at found
  rw [Std.TreeMap.getElem?_insert] at found
  split at found
  · cases found
    exact Files.after_exec_actions launch.keptLimits launch.inherited.ignoredSignals signal
  · contradiction

end SoloProcess

section SoloReturn
/-! Copy of private theorems in `ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.SoloReturn`. -/
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserProofs

theorem SoloFacts.modify {tid k} (h : SoloFacts tid k) (id : Tid) (f : Task → Task)
    (proc : ∀ t, (f t).process = t.process) (mode : ∀ t, SoloMode t.phase → SoloMode (f t).phase) :
    SoloFacts tid (k.modifyTask id f) := ⟨h.1.modifyTask _ _ proc,h.2.1.modify _ _ mode,h.2.2⟩

theorem SoloFacts.group {tid k} (h : SoloFacts tid k) (pid : ProcessId) (f : Process → Process)
    (lead : ∀ p, (f p).leaderExitStatus = p.leaderExitStatus) (act : ∀ p, (f p).signalActions = p.signalActions) :
    SoloFacts tid (k.modifyProcess pid f) :=
  ⟨h.1.modifyProcess _ _ lead,h.2.1,(Files.MetaKept.modifyProcess k pid f act).actions h.2.2⟩

theorem SoloReturning.modify {tid k} (h : SoloReturning tid k) (f : Task → Task)
    (proc : ∀ t, (f t).process = t.process) (phase : ∀ t, (f t).phase = t.phase)
    (table : ∀ t, (f t).fileTable = t.fileTable) : SoloReturning tid (k.modifyTask tid f) := by
  obtain ⟨t,found,active,files⟩ := h.active
  refine ⟨SoloFacts.modify h.facts _ _ proc (fun t ok => phase t ▸ ok),f t,?_,(phase t).trans active,?_⟩
  · rw [task?_modifyTask,ite_eq_left rfl,found]; rfl
  · rw [table]; exact files

theorem SoloReturning.dequeue {tid k t} (h : SoloReturning tid k) (row : k.task? tid = some t)
    (info : Signal.Info) : SoloReturning tid (Files.dequeueSignal k tid t info) := by
  obtain ⟨before,fr,active,files⟩ := h.active
  cases Option.some.inj (fr.symm.trans row)
  unfold Files.dequeueSignal
  split
  · refine SoloReturning.modify ?_ _ ?_ ?_ ?_
    all_goals try exact fun _ => rfl
    let next := {t with pendingSignals := t.pendingSignals.erase info}
    exact ⟨h.facts.set row next rfl (by simp [next,active,SoloMode]),next,
      by rw [task?_setTask,ite_eq_left rfl],active,files⟩
  · refine SoloReturning.modify ?_ _ ?_ ?_ ?_
    all_goals try exact fun _ => rfl
    exact ⟨SoloFacts.group h.facts _ _ (fun _ => rfl) (fun _ => rfl),t,row,active,files⟩

end SoloReturn

section SoloTransfer
/-! Copy of private theorems in `ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.SoloTransfer`. -/
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserProofs LinuxUser.Syscalls

theorem blockedObserved {s u tid r es t e w} (out : r.outcome = Outcome.blocked)
    (row : r.kernel.task? tid = some t) (phase : t.phase = .blocked e w)
    (step : Engine.completeSyscall P s tid r = .next u es) :
    (u.external.task? tid).map Task.phase = some (.blocked e w) := by
  simp only [Engine.completeSyscall,Rseq.guardTransition,out] at step
  split at step <;> try contradiction
  split at step
  · cases step; exact (congrArg (Option.map Task.phase) row).trans (congrArg some phase)
  · split at step <;> try contradiction
    split at step <;> try contradiction
    cases step
    change ((Rseq.scheduleRefreshFor r.kernel tid).task? tid).map Task.phase = _
    simp [Rseq.scheduleRefreshFor,task?_modifyTask,row,Rseq.scheduleRefresh,phase]

end SoloTransfer

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.Copies
