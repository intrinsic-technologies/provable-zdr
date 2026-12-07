import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.ExitCopies
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.ExitSource
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.SoloExitReady
import ProvableZdr.Gate.TraceProofs.SoloFatal

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserProofs LinuxUserProofs.VM LinuxUser.Syscalls

/-- An accepted last-child notification publishes directly, including when PID 1 is waiting. -/
theorem jointUnpaidNotify {s u tid t work answers events} (mi : MachineInv s) (off : tid ≠ pid1)
    (selected : s.external.current = some tid) (row : s.external.task? tid = some t)
    (phase : t.phase = .exiting work) (stage : work.stage = .notify)
    (code : ((s.external.process? t.process).bind (·.groupExit)).getD work.status = work.status)
    (step : Engine.step P s (.reply answers) = .next u events) :
    answers = [] ∧ events = [.exit tid.toProcessId work.status] ∧ u.external.task? tid = none ∧
      NoChildNotification ⟨s,.reply answers,u,events⟩ := by
  obtain ⟨next,gone,clear,packet⟩ := notificationOnly mi off selected row phase stage code
  have accept := packet answers
  rw [step] at accept
  split at accept <;> try contradiction
  obtain ⟨rfl,rfl⟩ := Step.Result.next.inj accept
  obtain ⟨_,facts⟩ := mi.procs
  exact ⟨by assumption,rfl,gone,facts.noNotification,clear⟩

/-- A missing modeled parent stops this very reply. Prefix safety excludes that result.
External parents are allowed, and both successful publication routes preserve the sink. -/
theorem soloUnpaidNotify {s : KernelState} {tid task proc work}
    (cur : s.external.current = some tid) (row : s.external.task? tid = some task)
    (one : s.external.tasks.toList = [(tid,task)]) (phase : task.phase = .exiting work)
    (stage : work.stage = .notify) (ordinary : task.process ≠ .namespaceInit)
    (group : s.external.process? task.process = some proc)
    (code : proc.groupExit.getD work.status = work.status)
    (nogap : ∀ g, Engine.step P s (.reply []) ≠ .gap g) :
    ∃ u, Engine.step P s (.reply []) = .next u [.exit task.process work.status] ∧
      u.external.pipes = s.external.pipes := by
  let k := s.external
  let ctx : Context := ⟨k,[],[],none,Engine.cpuInfo P⟩
  let retired := retireExitTask k tid task.process
  have empty := Src.Copies.retired_empty k tid task row one
  obtain ⟨update,frame,lookup⟩ := Src.Copies.ProcessesKept.retire
    k tid task.process task.process
  have entry : retired.process? task.process = some (update proc) := by rw [lookup,group]; rfl
  obtain ⟨adopted,q,reparent,gone,found,_,qg,_⟩ := reparent_last_ordinary retired tid task (update proc)
    {ctx with failedGrowths := some []} empty entry (by simp [ProcessId.requireNotGlobalInit,ordinary])
    (fun bad => (ordinary bad).elim)
  have identity := reparent_last retired tid task {ctx with failedGrowths := some []} empty (by simp [ordinary])
  have ae := congrArg Prod.fst (Except.ok.inj (reparent.symm.trans identity))
  have pipes : adopted.pipes = k.pipes := by
    rw [show adopted = _ from ae]
    exact (Src.Copies.reparent_fields retired _).1.trans
      (retire_task_fields k tid task.process).1
  have noThreads := List.isEmpty_iff.mp ((Std.TreeMap.isEmpty_toList).trans gone)
  have advance := runExitNotify_last k adopted tid task q work [] (some []) (Engine.cpuInfo P) none cur row phase stage
    reparent noThreads found (by simp [ProcessId.requireNotGlobalInit,ordinary])
  have status : q.groupExit.getD work.status = work.status := by rw [qg,(frame proc).2.2.1,code]
  simp only [status,ite_self] at advance
  rw [finishProcess_last adopted _ q _ _ found gone] at advance
  obtain ⟨ref,refAt,taskEq⟩ := taskAt?_of_task? row
  have noCall : s.external.pendingSyscall? tid = none := by
    simp [KernelData.pendingSyscall?,refAt,taskEq,phase,Task.Phase.syscallEntry?]
  cases parent : q.parentThread.isSome with
  | true =>
    simp only [parent,ite_true] at advance
    have bad := growingStacks_run_error (Exit.advance work) ctx _ advance (fun _ _ _ _ => nofun)
    have fail : runOutcome k [] (advanceExit work) (Engine.cpuInfo P) = .error (.gap "missing parent thread of an exiting process") := by
      simp only [runOutcome,advanceExit,ctx] at bad ⊢
      rw [bad]; rfl
    change runOutcome s.external _ _ _ = _ at fail
    exact False.elim (nogap (.feature "missing parent thread of an exiting process") (by simp [Engine.step,cur,noCall,row,phase,fail,Step.Result.ofStop]))
  | false =>
    simp only [parent,Bool.false_eq_true,ite_false] at advance
    let dst := if q.externalParent.isNone then
      {(publishExitStatus adopted task.process work.status work.status) with processes :=
        (publishExitStatus adopted task.process work.status work.status).processes.erase task.process}
      else publishExitStatus adopted task.process work.status work.status
    have done_ := growingStacks_run_ok (Exit.advance work) ctx _ _ advance
    have raw : runOutcome k [] (advanceExit work) (Engine.cpuInfo P) =
        .ok ⟨.exits,dst,[.exit task.process work.status]⟩ := by
      simp only [runOutcome,advanceExit,ctx] at done_ ⊢
      rw [done_]; rfl
    change runOutcome s.external _ _ _ = _ at raw
    refine ⟨{s with external := dst},?_,?_⟩
    · simp only [Engine.step,cur,Option.isNone_some,Bool.false_and,Bool.false_eq_true,ite_false,noCall,row,
        Option.map_some,phase,raw,Engine.completeSyscall,Rseq.guardTransition] at nogap ⊢
      split <;> rename_i h <;> simp only [h,ite_true,ite_false] at nogap
      · split <;> rename_i h2 <;> simp only [h2,ite_true,ite_false] at nogap
        · exact (nogap _ rfl).elim
        · rfl
      · exact (nogap _ rfl).elim
    · change dst.pipes = k.pipes
      unfold dst; split <;> exact pipes

/-- A silent installation extends the admitted solo prefix without publishing an exit. -/
theorem noGapAfterInstall {loaded tid ports past s piece selected}
    (safe : Llama2c.PrefixSafe loaded tid ports) (hist : AdmittedEdges loaded past s)
    (live : ∀ e ∈ past, Ladder.exitStatus? e.events = none)
    (install_ : AdmittedEdges s piece selected) (silent : piece.flatMap Edge.events = []) :
    ∀ g, Engine.step P selected (.reply []) ≠ .gap g := by
  intro g
  refine no_gap_after_prefix safe (Src.Copies.append_edges hist install_) ?_ (.reply []) g
  intro e member
  rcases List.mem_append.mp member with old | new
  · exact live e old
  · apply List.findSome?_eq_none_iff.mpr
    intro ev inside
    have hit : ev ∈ piece.flatMap Edge.events := List.mem_flatMap.mpr ⟨e,new,inside⟩
    rw [silent] at hit
    contradiction

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
