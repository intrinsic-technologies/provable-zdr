import ProvableZdr.Gate.Proof.Machine.ProcessDeparted
import ProvableZdr.Gate.Proof.Machine.ProcessExitCleanup

namespace ProvableZdr.Gate.Proof.Procs
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls

private theorem notifyStage {k : KernelData} {child tid task work}
    (h : HandlerState child k) (owner : k.task? tid = some task)
    (phase : task.phase = .exiting work) (stage : work.stage = .release) :
    HandlerState child (VM.finishExitStage k tid work .notify) := by
  have held : task.holdsResources = true := by simp [Task.holdsResources, Task.exitWork, phase, stage]
  refine ⟨h.facts.advanceExitWork owner phase held _, ⟨h.noKvm.files, h.noKvm.vms⟩,
    ⟨h.ready.root, ?_, h.ready.actions⟩, h.empty⟩
  rw [VM.finishExitStage_task]
  split
  · rename_i eq
    subst tid
    simpa only [Option.map_map, Function.comp_def] using h.ready.init
  · exact h.ready.init

/-- Resource release keeps the process table and the tasks left by the stage transition. -/
theorem exit_release_body {ctx last : Context} {tid task work child clear out}
    (h : HandlerState child ctx.kernel) (sockets : OnlyVsockSockets ctx.kernel)
    (selected : ctx.kernel.current = some tid) (owner : ctx.kernel.task? tid = some task)
    (phase : task.phase = .exiting work) (stage : work.stage = .release)
    (raw : (Exit.advance work clear).run ctx = .ok (out, last)) :
    out = .exits ∧ HandlerState child last.kernel ∧ OnlyVsockSockets last.kernel ∧
    last.kernel.tasks = (VM.finishExitStage ctx.kernel tid work .notify).tasks ∧
    last.kernel.processes = ctx.kernel.processes := by
  obtain ⟨k, answers, events, growths, cpu⟩ := ctx
  rw [VM.exit_release_run k tid task work clear answers events growths cpu selected owner stage] at raw
  cases released : (VM.finishExitStage k tid work .notify).releaseDeparted [task] with
  | error stop => rw [released] at raw; contradiction
  | ok pair =>
    obtain ⟨next, more⟩ := pair
    rw [released] at raw
    cases raw
    exact ⟨rfl, Departed.release_frame (notifyStage h owner phase stage) sockets
      (LinuxUser.KernelData.releaseDepartedE_of_ok released)⟩

/-- The release stage preserves the process facts, including resource lookups for tasks
whose holdsResources flag is true. -/
theorem exit_release_completed {s u : KernelState} {tid task work child answers r es}
    (mi : MachineInv s) (old : Facts s.external child) (current : s.external.current = some tid)
    (found : s.external.task? tid = some task) (phase : task.phase = .exiting work)
    (stage : work.stage = .release)
    (ran : runOutcome s.external answers (advanceExit work) (Engine.cpuInfo P) = .ok r)
    (done_ : Engine.completeSyscall P s tid r = .next u es) : Facts u.external child := by
  apply exit_stage_of (A := fun k => HandlerState child k ∧ OnlyVsockSockets k)
    ⟨HandlerState.of_machine mi old, mi.sockets⟩ _ current found _ ran done_
  · intro k id start count perm kind h
    refine ⟨h.1.grow id start count perm kind, ?_⟩
    unfold StackGrowth.grow
    split <;> exact h.2
  · intro ctx last v h selected owner raw
    obtain ⟨exits, kept, _⟩ := exit_release_body h.1 h.2 selected owner phase stage raw
    exact ⟨exits, kept.facts⟩

end ProvableZdr.Gate.Proof.Procs
