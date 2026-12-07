import ProvableZdr.Gate.Proof.Machine.KernelFrame.Teardown
import ProvableZdr.Gate.Proof.Machine.ProcessExitMemory
import ProvableZdr.Gate.TraceProofs.PrefixReplies
import LinuxUserProofs.VM.ExitStaged
import ProvableZdr.Gate.LinuxLemmas.Close
import ProvableZdr.Gate.LinuxLemmas.TerminalFiles

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserProofs LinuxUser.Syscalls

/-- Before notification, the sole task keeps its process. The cleanup may copy
a private page, grow the stack, or store to a user-supplied cleanup address. -/
def SoloStageUpdate (k u : KernelData) (tid : Tid) (prior : Task.ExitWork) : Prop :=
  ∃ (v : KernelData) (w : Task.ExitWork), v.tasks = k.tasks ∧ v.processes = k.processes ∧ w.wait = prior.wait ∧
    u = {v.modifyTask tid (fun t => {t with phase := .exiting w}) with current := none}

private theorem memRows {k u} (frame : Procs.MemoryFrame k u) : u.tasks = k.tasks ∧ u.processes = k.processes := by
  cases frame
  exact ⟨rfl,rfl⟩

theorem cleanupRaw {ctx last : Context} {out tid task clear} {work : Task.ExitWork}
    (current : ctx.kernel.current = some tid) (row : ctx.kernel.task? tid = some task)
    (waits : GateWaits ctx.kernel) (stage : work.stage = .cleanup)
    (ran : (Exit.advance work clear).run ctx = .ok (out,last)) :
    out = .exits ∧ ∃ (v : KernelData) (w : Task.ExitWork), Procs.MemoryFrame ctx.kernel v ∧ w.wait = work.wait ∧
      last.kernel = {v.modifyTask tid (fun t => {t with phase := .exiting w}) with current := none} := by
  unfold Exit.advance at ran
  obtain ⟨who,c1,first,rest⟩ := run_bind_ok ran
  obtain ⟨same,selected⟩ := run_getCurrent first
  subst c1
  have whoEq := Option.some.inj (selected.symm.trans current)
  subst who
  obtain ⟨t,c2,read,rest2⟩ := run_bind_ok rest
  obtain ⟨same,present⟩ := run_getCurrentTask read
  subst c2
  have taskEq : t = task := Option.some.inj (present.symm.trans (by simp [KernelData.currentTask?,selected,row]))
  subst t
  have actual := Transfers.run_get_bind rest2
  simp only [stage] at actual
  split at actual
  · obtain ⟨b,mid,stored,finish⟩ := run_bind_ok actual
    have frame := Procs.MemoryFrame.scalar stored
    cases finish
    exact ⟨rfl,mid.kernel,{work with stage := .cleanup, childTidStore := none},frame,rfl,rfl⟩
  · split at actual
    · cases actual
      let entered := {work with
        stage := .cleanup
        pfExiting := true
        status := ((ctx.kernel.process? task.process).bind (·.groupExit)).getD work.status}
      exact ⟨rfl,ctx.kernel,entered,.refl _,rfl,rfl⟩
    · obtain ⟨_,mid,action,finish⟩ := run_bind_ok actual
      have frame := Procs.MemoryFrame.exitCleanup waits action
      cases finish
      exact ⟨rfl,mid.kernel,{work with stage := .release},frame,rfl,rfl⟩

theorem soloCleanup {k : KernelData} {tid task work answers cpu r}
    (cur : k.current = some tid) (row : k.task? tid = some task) (waits : GateWaits k)
    (stage : work.stage = .cleanup) (ran : runOutcome k answers (advanceExit work) cpu = .ok r) :
    r.outcome = .exits ∧ SoloStageUpdate k r.kernel tid work := by
  obtain ⟨last,body,eq⟩ := Walk.runOutcome_ok ran
  rw [eq]
  unfold advanceExit at body
  apply KernelFrame.stack_retries (Q := fun out u => out = .exits ∧ SoloStageUpdate k u tid work) _ body
  intro c next out growth ok
  have quiet := growth.quiet
  obtain ⟨status,v,w,frame,wait,same⟩ := cleanupRaw (quiet.current.trans cur)
    (by simpa only [KernelData.task?,quiet.tasks] using row) (waits.of_tasks quiet.tasks) stage ok
  exact ⟨status,v,w,(memRows frame).1.trans quiet.tasks,(memRows frame).2.trans quiet.processes,wait,same⟩

/-- Dropping this table cannot publish a TCP close. On lean-x86 every socket is AF_VSOCK,
so this holds of every table (`LinuxLemmas.TerminalFiles`). -/
theorem soloTerminalFiles {loaded tid ports past s t} (safe : Llama2c.PrefixSafe loaded tid ports)
    (history : AdmittedEdges loaded past s) (prior : ∀ e ∈ past, Ladder.exitStatus? e.events = none)
    (row : s.external.task? tid = some t) : VM.TerminalFilesQuiet s.external t.fileTable :=
  trivial

/-- Dropping the last table at release leaves the same task queued to notify. -/
theorem soloRelease {k : KernelData} {tid task work answers cpu r}
    (cur : k.current = some tid) (row : k.task? tid = some task) (one : k.tasks.toList = [(tid,task)])
    (phase : task.phase = .exiting work) (stage : work.stage = .release)
    (wait : work.wait = none) (files : VM.TerminalFilesQuiet k task.fileTable)
    (ran : runOutcome k answers (advanceExit work) cpu = .ok r) : r.outcome = .exits ∧
    r.kernel = VM.finishExitStage k tid work .notify := by
  let base := VM.finishExitStage k tid work .notify
  let marked := {task with phase := .exiting {work with stage := .notify}}
  have rows : base.tasks.toList = [(tid,marked)] :=
    (privconst% LinuxUserProofs.VM.ExitStaged LinuxUserProofs.VM.aloneModify) k tid task _ row one
  have release : base.releaseDeparted [task] = .ok base :=
    VM.releaseDeparted_terminal (by simp [rows,marked,Task.holdsResources,Task.exitWork])
  have raw := VM.exit_release_run k tid task work none answers [] (some []) cpu cur row stage
  rw [release] at raw
  dsimp only at raw
  rw [LinuxUser.Syscalls.setReleased_run] at raw
  dsimp only [Except.map] at raw
  let ctx : Context := ⟨k,answers,[],none,cpu⟩
  have done_ := VM.growingStacks_run_ok (Exit.advance work) ctx _ _ raw
  simp only [runOutcome,advanceExit,ctx] at ran done_
  rw [done_] at ran
  cases answers <;> cases ran
  exact ⟨rfl,rfl⟩

end ProvableZdr.Gate.Proof.Extra.EngineReplay
