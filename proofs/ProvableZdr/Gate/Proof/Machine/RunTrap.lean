import ProvableZdr.Gate.Proof.Machine.Defs
import ProvableZdr.Gate.Proof.MachineProcsTrap
import ProvableZdr.Gate.Proof.Files.CreateRun
import ProvableZdr.Gate.TraceProofs.GeneratedPlatformFrame

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUserProofs VM

/-- An accepted synchronous trap stages a group exit. Recover the group and its
dispositions after instruction retries from the actual source of the run. -/
theorem accepted_trap_groupExit {s mid u : KernelState} {i tid trap es}
    (mi : MachineInv s) (task : KernelData.UserExecution s.external tid)
    (ran : Attempt.run P s task i = .trap trap mid) (ref : KernelData.TaskAt mid.external tid)
    (edge : Engine.trapped P mid ref trap i.failingFrameGrowths = .next u es) :
    ∃ (proc : Process) (signal : Nat),
      mid.external.process? ref.task.process = some proc ∧ ref.task.process ≠ .namespaceInit ∧
      u = {mid with external :=
        startGroupExitMembers mid.external ref.task.process proc (.killed signal true) (mid.external.threadsInOrder ref.task.process)} := by
  obtain ⟨host, groups, threads⟩ := Files.attempt_processes
    ProvableZdr.Gate.FrameProofs.generatedPlatformFrame i task (.inr (.inr ⟨trap, ran⟩))
  have same := threads tid
  rw [show mid.external.task? tid = some ref.task from Option.get_mem ref.present,
    show s.external.task? tid = some task.task from Option.get_mem task.present] at same
  obtain ⟨_, facts⟩ := mi.procs
  obtain ⟨proc, was⟩ := Procs.row_process (t := task.task) facts.tasks (Option.get_mem task.present)
  have present : mid.external.process? ref.task.process = some proc := by
    simpa only [KernelData.process?, groups, Option.some.inj same] using was
  have actions : Files.defaultActions mid.external := fun q p hit =>
    mi.defaultActions q p (by simpa only [KernelData.process?, groups] using hit)
  by_cases parent : ref.task.process = .namespaceInit
  · exact ((privconst% ProvableZdr.Gate.Proof.Files.CreateRun ProvableZdr.Gate.Proof.Files.trapped_init)
      ref parent (host.trans mi.pid1.pid1Process.rootNamespace) (actions .namespaceInit) edge).elim
  obtain ⟨init, found, root, _, _⟩ := mi.pid1.pid1Process.task
  have live := threads pid1
  rw [found] at live
  obtain ⟨top, lookup, group⟩ := Option.map_eq_some_iff.mp live
  cases gap : Signal.pastEndGap mid.external ref.task trap with
  | true => simp [Engine.trapped, present, gap] at edge
  | false =>
    cases sig : (if Signal.pastEndFault mid.external ref.task trap then some Signal.SIGBUS
        else Signal.trapSignal trap mid) with
    | none => simp [Engine.trapped, present, gap, sig] at edge
    | some signal =>
      have unhandled := forcedHandler_of_disposition (task := ref.task) (actions _ _ present signal)
      obtain ⟨model, _, _, _⟩ := unhandled_child_trap ref trap _ present parent
        (Procs.fatal_has_peer lookup (group.trans root) parent)
        (by simp [ProcessId.requireNotGlobalInit, parent]) gap sig unhandled
      exact ⟨proc, signal, present, parent, (Step.Result.next.inj (edge.symm.trans model)).1⟩

end ProvableZdr.Gate.Proof
