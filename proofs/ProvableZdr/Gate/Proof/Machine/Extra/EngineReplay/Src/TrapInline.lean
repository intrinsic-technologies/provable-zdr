import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.SoloTrapFiles
import ProvableZdr.Gate.TraceProofs.SoloFatal
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.SoloProcess
import ProvableZdr.Gate.LinuxLemmas.TerminalFiles

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserProofs LinuxUserProofs.VM
open LinuxUser.Syscalls

private theorem beforeNotify {k : KernelData} {t task proc status}
    (located : k.task? t = some task) (alone : k.tasks.toList = [(t,task)])
    (files : TerminalFilesQuiet k task.fileTable)
    (phase : task.phase = .exiting (stagedWork proc status .enter)) (robust : task.robustHead = 0)
    (group : ((k.process? task.process).bind (·.groupExit)).getD (proc.groupExit.getD status) =
      proc.groupExit.getD status) :
    ∃ dst fin, dst.current = some t ∧ dst.task? t = some fin ∧ dst.tasks.toList = [(t,fin)] ∧
      fin.phase = .exiting (stagedWork proc status (.stage .notify)) ∧ fin.process = task.process ∧
      dst.processes = k.processes ∧ dst.pipes = k.pipes ∧
      (Exit.runStages t).run ⟨k,[],[],none,{}⟩ =
        ((Exit.advance (stagedWork proc status (.stage .notify))).run ⟨dst,[],[],none,{}⟩).map
          (fun result => ((),result.2)) := by
  let work := stagedWork proc status
  let enter := enterExit {k with current := some t} t (work .enter)
  let clean := finishExitStage {enter with current := some t} t (work (.stage .cleanup)) .release
  let release := finishExitStage {clean with current := some t} t (work (.stage .release)) .notify
  let updated := fun stage => {task with phase := .exiting (work (.stage stage))}
  have first : enter.task? t = some (updated .cleanup) := by
    change (({k with current := some t} : KernelData).modifyTask t _).task? t = _
    rw [task?_modifyTask,ite_eq_left rfl]; change (k.task? t).map _ = _; rw [located]; rfl
  have batch := (privconst% LinuxUserProofs.VM.ExitStaged LinuxUserProofs.VM.aloneModify)
  have list₁ : enter.tasks.toList = [(t,updated .cleanup)] := batch _ t task _ located alone
  have second : clean.task? t = some (updated .release) := by
    rw [finishExitStage_task,ite_eq_left rfl]; change (enter.task? t).map _ = _; rw [first]; rfl
  have list₂ : clean.tasks.toList = [(t,updated .release)] := batch _ t (updated .cleanup) _ first list₁
  have third : release.task? t = some (updated .notify) := by
    rw [finishExitStage_task,ite_eq_left rfl]; change (clean.task? t).map _ = _; rw [second]; rfl
  have list₃ : release.tasks.toList = [(t,updated .notify)] := batch _ t (updated .release) _ second list₂
  refine ⟨{release with current := some t},updated .notify,rfl,third,list₃,rfl,rfl,rfl,rfl,?_⟩
  apply runStages_notify t k enter clean release none [] none {} (w₀ := work .enter)
    (w₁ := work (.stage .cleanup)) (w₂ := work (.stage .release)) (w₃ := work (.stage .notify))
  any_goals simp [located,phase,first,second,third,updated,work,Task.exitWork,stagedWork]
  · exact (privconst% LinuxUserProofs.VM.ExitStaged LinuxUserProofs.VM.runEnter)
      _ t task _ [] {} rfl located phase rfl rfl rfl group
  · exact (privconst% LinuxUserProofs.VM.ExitStaged LinuxUserProofs.VM.runCleanupWithGrowths)
      _ t _ _ [] {} rfl first rfl rfl rfl rfl robust list₁
  · -- lean-x86: `releaseDeparted` returns the kernel alone, and `releaseDeparted_terminal`
    -- no longer takes the terminal-files hypothesis.
    have terminal : release.releaseDeparted [updated .release] = .ok release :=
      releaseDeparted_terminal (k := release) (departed := [updated .release])
        (by simp [list₃,updated,Task.holdsResources,Task.exitWork,work,stagedWork])
    change (Exit.advance (work (.stage .release)) none).run
      ⟨{clean with current := some t},[],[],none,{}⟩ = .ok (.exits,⟨release,[],[],none,{}⟩)
    rw [exit_release_run {clean with current := some t} t (updated .release) (work (.stage .release)) none [] [] none {} rfl second rfl]
    rw [show (finishExitStage {clean with current := some t} t _ .notify).releaseDeparted _ = _
      from terminal]
    -- The stage installs the release with `setReleased`, whose outputs are empty: no socket left.
    simp only [setReleased_run, KernelData.releaseOutputs_of_sockets
      (before := {clean with current := some t}) (after := release) rfl, List.append_nil]
    try rfl

theorem inlineFatalResult {k : KernelData} {tid task proc} (status : ExitStatus)
    (row : k.task? tid = some task) (alone : k.tasks.toList = [(tid,task)])
    (phase : FatalSource task.phase) (group : k.process? task.process = some proc)
    (ordinary : task.process ≠ .namespaceInit) (robust : task.robustHead = 0)
    (clear : task.clearChildTid = 0) (files : TerminalFilesQuiet k task.fileTable)
    : runOutcome k [] (Exit.fatal task.process status) = .error (.gap "missing parent thread of an exiting process") ∨
      ∃ final, runOutcome k [] (Exit.fatal task.process status) =
        .ok ⟨.exits,final,[.exit task.process (proc.groupExit.getD status)]⟩ ∧ final.pipes = k.pipes := by
  let queued := startGroupExit k tid task proc status
  let updated := {task with phase := .exiting (stagedWork proc status .enter), pendingSignals := [], rseq := none, rseqNotify := false}
  let marked := {proc with groupExit := some (proc.groupExit.getD status)}
  obtain ⟨found,list,pg⟩ := soloGroupStart row alone phase group status
  have stored := (KernelFrame.Stored.groupExit k task.process proc status [(tid,task)]).fields
  have tables : queued.fileTables = k.fileTables := by
    simpa only [KernelFrame.storage,queued,startGroupExit] using congrArg KernelData.fileTables stored
  have opened : queued.openFiles = k.openFiles := by
    simpa only [KernelFrame.storage,queued,startGroupExit] using congrArg KernelData.openFiles stored
  have socks : queued.sockets = k.sockets := by
    simpa only [KernelFrame.storage,queued,startGroupExit] using congrArg KernelData.sockets stored
  have quiet : TerminalFilesQuiet queued updated.fileTable := trivial
  obtain ⟨dst,last,cur,atEnd,one,endPhase,pid,groups,pipes,stages⟩ := beforeNotify
    (task := updated) (k := queued) (proc := proc) (status := status) found list quiet rfl robust
    (by rw [pg]; rfl)
  have lastGroup : dst.process? last.process = some marked := by
    change dst.processes.get? last.process = _
    rw [groups,pid]; exact pg
  have off : last.process ≠ .namespaceInit := pid ▸ ordinary
  have final := notify_last_parent dst tid last marked _ cur atEnd one endPhase rfl lastGroup rfl
    (by simp [ProcessId.requireNotGlobalInit,off]) (fun eq => (off eq).elim)
  have members : k.threadsInOrder task.process = [(tid,task)] := by simp [KernelData.threadsInOrder,alone]
  have size : queued.tasks.size = 1 := by rw [← Std.TreeMap.length_toList,list]; rfl
  have raw := soloInlineStages status group members phase robust clear ordinary size
  cases parent : lastExitParent last.process tid dst.namespaceReaper marked.parentThread with
  | some p =>
    rw [stages,final.1 (by rw [parent]; rfl)] at raw
    exact .inl (by simp only [runOutcome,raw]; rfl)
  | none =>
    obtain ⟨v,ended,_⟩ := final.2 parent
    have snapshot := last_notify_pipes cur atEnd one off rfl ended
    rw [stages,ended] at raw
    refine .inr ⟨v,?_,?_⟩
    · simp [runOutcome,raw,pid,stagedWork]; rfl
    · apply snapshot.trans (pipes.trans ?_)
      simpa only [KernelFrame.storage,queued,startGroupExit] using congrArg KernelData.pipes stored

open LinuxUserProofs.EngineProjection

theorem soloTrapOutcome {loaded tid ports history s mid i trap sig}
    (safe : Llama2c.PrefixSafe loaded tid ports) (hist : AdmittedEdges loaded history s)
    (prior : ∀ e ∈ history, Ladder.exitStatus? e.events = none)
    (sr : KernelData.UserExecution s.external tid) (registered : s.external.userExecution? tid = some sr)
    (ran : Attempt.run P s sr i = .trap trap mid) (site : TrapSite mid tid)
    (phase : site.caller.task.phase = .trapped trap)
    (owners : SoloOwners tid s.external) (ordinary : tid.toProcessId ≠ .namespaceInit)
    (noExit : site.proc.groupExit = none) (route : trapRoute mid site.caller.task trap = .ok sig)
    (defaulted : Engine.forcedHandler site.proc site.caller.task sig = none) :
    ∃ retired k, FatalOutcome site sig retired k ∧ k.pipes = mid.external.pipes ∧
      (retired = false → (k.task? tid).bind Task.exitWork = some (stagedWork site.proc (.killed sig true) .enter)) := by
  have row := TaskAt.lookup site.caller
  have one := (owners.attempt sr (.inr (.inr ⟨_,ran⟩))).singleton row
  have off : site.caller.task.process ≠ .namespaceInit := site.leader ▸ ordinary
  have reset : mid.external.clearUnkillable site.caller.task.process = mid.external := by
    simp [KernelData.clearUnkillable,off]
  have source : FatalSource site.caller.task.phase := .inr (.inl ⟨_,phase⟩)
  let status := ExitStatus.killed sig true
  by_cases cleanup : site.caller.task.robustHead ≠ 0 ∨ site.caller.task.clearChildTid ≠ 0
  · have members : mid.external.threadsInOrder site.caller.task.process = [(tid,site.caller.task)] := by
      simp [KernelData.threadsInOrder,one]
    have raw := fatalWithCleanup status site.group (show (tid,site.caller.task) ∈ _ from members ▸ List.mem_cons_self) cleanup off
    rw [members] at raw
    refine ⟨false,startGroupExit mid.external tid site.caller.task site.proc status,?_,?_,?_⟩
    · simpa [FatalOutcome,reset,fatalExitEvents,startGroupExit,status] using raw
    · simpa only [KernelFrame.storage,startGroupExit] using congrArg KernelData.pipes (KernelFrame.Stored.groupExit mid.external site.caller.task.process site.proc status [(tid,site.caller.task)]).fields
    · intro _
      rw [(soloGroupStart row one source site.group status).1]
      rfl
  · have robust : site.caller.task.robustHead = 0 := Classical.byContradiction (fun h => cleanup (.inl h))
    have clear : site.caller.task.clearChildTid = 0 := Classical.byContradiction (fun h => cleanup (.inr h))
    rcases inlineFatalResult status row one source site.group off robust clear (terminalTrapFiles safe hist prior sr site.caller ran)
      with fail | ⟨final,raw,pipes⟩
    · apply False.elim
      apply no_gap_after_prefix safe hist prior (.run i) _
      rw [engineStep_trap sr.selected registered ran site.registered,
        trapped_default site.caller site.group P trap i.failingFrameGrowths route defaulted,reset,fail]
      rfl
    · exact ⟨true,final,by simpa [FatalOutcome,KernelData.clearUnkillable,ordinary,fatalExitEvents,noExit,site.leader,status] using raw,pipes,by intro impossible; cases impossible⟩

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
