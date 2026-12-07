import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.NetworkPackets
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.ExitSource
import ProvableZdr.Gate.Proof.Machine.Extra.RunResources
import ProvableZdr.Gate.TraceProofs.SoloFatal

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserProofs LinuxUserProofs.VM LinuxUserProofs.EngineProjection

theorem jointTrapCleanup {h j w idx q run joint i a fault sig}
    (inv : Invariant installed h j w) (src : SourceFacts h j)
    (rec : Recorded h idx q run joint) (cur : Current h idx q run.tid)
    (child : run.tid ≠ pid1) (engine : childExecutable j run.tid = some 4)
    (jr : KernelData.UserExecution j.external run.tid) (ran : Attempt.run P j jr i = .trap fault a)
    (site : TrapSite a run.tid) (phase : site.caller.task.phase = .trapped fault) :
    let next := site.queued sig
    let status := ExitStatus.killed sig true
    let work := stagedWork site.proc status .enter
    site.proc.groupExit = none ∧ DeferredTrap site fault ∧
      ∃ t, next.task? run.tid = some t ∧ t.phase = .exiting work ∧
        ((next.process? t.process).bind Process.groupExit).getD work.status = work.status ∧
        ExitReady {a with external := next} run.tid t work run.sink := by
  intro next status work
  have mi := src.machine
  have row := TaskAt.lookup jr.toTaskAt
  have stopped := TaskAt.lookup site.caller
  have user : jr.task.phase = .user := Procs.user_of_isUser jr.user
  have live : jr.task.exitWork = none := by simp [Task.exitWork,user]
  have quiet := currentEngineQuiet inv src rec cur row live engine
  have signals := attempt_signalFrame generatedPlatformFrame.signalFrame run.tid i jr (.inr (.inr ⟨_,ran⟩))
  rw [row,stopped] at signals
  have view := Option.some.inj signals
  simp only [taskSignalView,Prod.mk.injEq] at view
  obtain ⟨_,_,pending,wake,blocked⟩ := view
  have quiet' : site.caller.task.signalPending = false := by
    simpa only [Task.signalPending,Task.unblockedSignals,←pending,←wake,←blocked] using quiet
  obtain ⟨_,groups,rows⟩ := Files.attempt_processes generatedPlatformFrame i jr (.inr (.inr ⟨_,ran⟩))
  obtain ⟨_,facts⟩ := mi.procs
  have leaders : Procs.TaskLeaders a.external := by
    intro id t hit
    have same := rows id
    rw [hit] at same
    obtain ⟨old,prior,eq⟩ := Option.map_eq_some_iff.mp same.symm
    exact eq.symm.trans (facts.leaders _ _ prior)
  have members := Procs.ExitGroupCall.members leaders stopped
  have ordinary : run.tid.toProcessId ≠ .namespaceInit := by
    intro eq; apply child; generalize who : run.tid = tid at eq ⊢; cases tid; cases eq; rfl
  have parents := rows pid1
  obtain ⟨_,atInit,root,_,_⟩ := mi.pid1.pid1Process.task
  rw [atInit] at parents
  obtain ⟨_,parent,pr⟩ := Option.map_eq_some_iff.mp parents
  have peer := Procs.fatal_has_peer parent (pr.trans root) (site.leader ▸ ordinary)
  rw [members] at peer
  have size : 0 < a.external.tasks.size := by
    rw [← Std.TreeMap.length_toList]
    exact List.length_pos_of_mem (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr stopped)
  have defer : DeferredTrap site fault := ⟨phase,quiet',members,ordinary,.inl (by simp only [List.length_singleton] at peer; omega)⟩
  have alive := src.extra.replay.unkilled child row live engine (by intro ctx ph; cases user.symm.trans ph)
  have pg : j.external.process? run.tid.toProcessId = some site.proc := by
    simpa only [KernelData.process?,groups,site.leader] using site.group
  simp [Unkilled,pg] at alive
  have changed := (queued_trap (k := a.external) (tid := run.tid) site.proc status phase quiet').1
  let marked := Rseq.clear {site.caller.task with phase := .exiting work, pendingSignals := []}
  have atEnd : next.task? run.tid = some marked := by
    change (queuedTrap a.external run.tid site.caller.task site.proc status).tasks.get? run.tid = _
    rw [changed]
    change (a.external.modifyTask run.tid _).task? run.tid = _
    rw [task?_modifyTask,ite_eq_left rfl,stopped]; rfl
  have committed := startGroupExit_commits a.external site.group status [(run.tid,site.caller.task)]
  refine ⟨alive.1.1,defer,marked,atEnd,rfl,?_,?_⟩
  · change ((next.process? site.caller.task.process).bind Process.groupExit).getD work.status = work.status
    rw [show (next.process? site.caller.task.process).bind Process.groupExit = _ from committed]; rfl
  · have attempt := @Files.attempt_relation KernelFrame.RunEdits KernelFrame.RunEdits.trans
      (fun s u stamp fault ran => .generated (generatedPlatformFrame s u stamp fault ran))
      (fun h => .repair h) (fun h => .growth h)
    have resources := (privconst% ProvableZdr.Gate.Proof.Machine.Extra.RunResources
      ProvableZdr.Gate.Proof.Extra.KernelStop.Resources.run) (attempt i jr (.inr (.inr ⟨_,ran⟩)))
      (KernelStop.Resources.initial src.extra.stop src.extra.prefixRest.noStarting)
    refine ⟨rfl,(resources.rows _ _ stopped).robust,?_⟩
    apply List.any_eq_false.mpr
    rintro ⟨id,other⟩ mem tests
    obtain ⟨⟨diff,_⟩,same⟩ := Bool.and_eq_true_iff.mp tests |>.imp_left Bool.and_eq_true_iff.mp
    have off : id ≠ run.tid := by simpa using diff
    have hit : next.task? id = some other := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp mem
    change (queuedTrap a.external run.tid site.caller.task site.proc status).tasks.get? id = _ at hit
    rw [changed] at hit
    change (a.external.modifyTask run.tid _).task? id = _ at hit
    rw [task?_modifyTask] at hit
    split at hit
    · rename_i same; exact off same.symm
    have kept := ChildKept.attempt generatedPlatformFrame i jr (.inr (.inr ⟨_,ran⟩))
    obtain ⟨old,was,fields⟩ := kept.tasks _ _ hit
    obtain ⟨orig,origRow,origFields⟩ := kept.tasks _ _ stopped
    cases Option.some.inj (row.symm.trans origRow)
    have parentId := (privconst% ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Exit
      ProvableZdr.Gate.Proof.Extra.EngineReplay.onlyInitPeer) mi child row off was
    subst id
    have parentImage := mi.childCalls.gate.init old was
    change (other.space == site.caller.task.space) = true at same
    simp only [childExecutable,was,row,Option.bind_some] at parentImage engine
    rw [← fields.1,beq_iff_eq.mp same,origFields.1,engine] at parentImage
    contradiction

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
