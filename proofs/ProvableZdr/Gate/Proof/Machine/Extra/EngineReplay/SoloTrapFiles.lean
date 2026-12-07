import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.SoloFatalStart
import ProvableZdr.Gate.Proof.Machine.ChildKept
import ProvableZdr.Gate.TraceProofs.PrefixReplies
import LinuxUserProofs.VM.ExitStaged
import ProvableZdr.Gate.LinuxLemmas.Socket
import ProvableZdr.Gate.LinuxLemmas.Close
import ProvableZdr.Gate.LinuxLemmas.TerminalFiles

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserProofs LinuxUserProofs.VM
open LinuxUser.Syscalls

/-- After a synchronous fault, the task's table reaches no TCP socket. On lean-x86 every
socket is AF_VSOCK, so this holds of every table (`LinuxLemmas.TerminalFiles`). -/
theorem terminalTrapFiles {loaded tid ports past s i mid trap} (safe : Llama2c.PrefixSafe loaded tid ports)
    (admitted : AdmittedEdges loaded past s) (live : ∀ e ∈ past, Ladder.exitStatus? e.events = none)
    (sr : KernelData.UserExecution s.external tid) (ref : KernelData.TaskAt mid.external tid)
    (ran : Attempt.run P s sr i = .trap trap mid) : TerminalFilesQuiet mid.external ref.task.fileTable :=
  trivial

/-- The last task's enter, cleanup and release steps reach its notification. On lean-x86 the release
keeps the terminal snapshot whenever no task still holds resources. -/
private theorem beforeNotify {k : KernelData} {t task proc status}
    (located : k.task? t = some task) (alone : k.tasks.toList = [(t,task)])
    (files : TerminalFilesQuiet k task.fileTable)
    (phase : task.phase = .exiting (stagedWork proc status .enter)) (robust : task.robustHead = 0)
    (group : ((k.process? task.process).bind (·.groupExit)).getD (proc.groupExit.getD status) =
      proc.groupExit.getD status) :
    ∃ dst fin, dst.current = some t ∧ dst.task? t = some fin ∧ dst.tasks.toList = [(t,fin)] ∧
      fin.phase = .exiting (stagedWork proc status (.stage .notify)) ∧ fin.process = task.process ∧
      dst.processes = k.processes ∧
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
  refine ⟨{release with current := some t},updated .notify,rfl,third,list₃,rfl,rfl,rfl,?_⟩
  apply runStages_notify t k enter clean release none [] none {} (w₀ := work .enter)
    (w₁ := work (.stage .cleanup)) (w₂ := work (.stage .release)) (w₃ := work (.stage .notify))
  any_goals simp [located,phase,first,second,third,updated,work,Task.exitWork,stagedWork]
  · exact (privconst% LinuxUserProofs.VM.ExitStaged LinuxUserProofs.VM.runEnter)
      _ t task _ [] {} rfl located phase rfl rfl rfl group
  · exact (privconst% LinuxUserProofs.VM.ExitStaged LinuxUserProofs.VM.runCleanupWithGrowths)
      _ t _ _ [] {} rfl first rfl rfl rfl rfl robust list₁
  · have terminal : release.releaseDeparted [updated .release] = .ok release := by
      apply releaseDeparted_terminal
      simp [list₃,updated,Task.holdsResources,Task.exitWork,work,stagedWork]
    have silent : KernelData.releaseOutputs {clean with current := some t} release = [] :=
      KernelData.releaseOutputs_of_sockets rfl
    change (Exit.advance (work (.stage .release)) none).run
      ⟨{clean with current := some t},[],[],none,{}⟩ = .ok (.exits,⟨release,[],[],none,{}⟩)
    rw [exit_release_run {clean with current := some t} t (updated .release) (work (.stage .release)) none [] [] none {} rfl second rfl]
    rw [show (finishExitStage {clean with current := some t} t _ .notify).releaseDeparted _ = _
      from terminal]
    dsimp only
    rw [LinuxUser.Syscalls.setReleased_run]
    dsimp only [Except.map]
    rw [silent]
    rfl

/-- A successful inline fatal exit of the sole ordinary task reports its
status before any further user instruction. A missing modeled parent stops
the exit and cannot produce an accepted trap. -/
theorem inlineFatalReports {k : KernelData} {tid task proc} (status : ExitStatus)
    (row : k.task? tid = some task) (alone : k.tasks.toList = [(tid,task)])
    (phase : FatalSource task.phase) (group : k.process? task.process = some proc)
    (ordinary : task.process ≠ .namespaceInit) (robust : task.robustHead = 0)
    (clear : task.clearChildTid = 0) (files : TerminalFilesQuiet k task.fileTable)
    {r} (ran : runOutcome k [] (Exit.fatal task.process status) = .ok r) :
    r.events = [.exit task.process (proc.groupExit.getD status)] := by
  let queued := startGroupExit k tid task proc status
  let updated := {task with phase := .exiting (stagedWork proc status .enter), pendingSignals := [], rseq := none, rseqNotify := false}
  let marked := {proc with groupExit := some (proc.groupExit.getD status)}
  obtain ⟨found,list,pg⟩ := soloGroupStart row alone phase group status
  have quiet : TerminalFilesQuiet queued updated.fileTable := trivial
  obtain ⟨dst,last,cur,atEnd,one,endPhase,pid,groups,stages⟩ := beforeNotify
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
    simp only [runOutcome,raw] at ran
    contradiction
  | none =>
    obtain ⟨v,ended,_⟩ := final.2 parent
    rw [stages,ended] at raw
    simp only [runOutcome,raw] at ran
    cases ran
    exact congrArg (fun p => [Event.exit p (proc.groupExit.getD status)]) pid

end ProvableZdr.Gate.Proof.Extra.EngineReplay
