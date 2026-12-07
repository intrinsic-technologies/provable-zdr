import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.SrcPremises
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.PremiseTypes
import ProvableZdr.Gate.Proof.Sub.ChildExecPath.ChildProcessor
import ProvableZdr.Gate.Proof.Machine.Extra

/-!
# `RunCoreChild`: the selected pre-exec child is ready to step

At a reached state whose selected task is a child of PID 1 outside `/engine` and in user mode, the
processor is `ReadyToStepCore` (TF/RF clear, no debug latches, no pending event, …).

The child's incarnation (`Extra.ChildTrack.incarnation`) has a walk whose last phase `Holds`:

* `setup j` or `reporter j`: `ChildProcessor.thread` at a `.user` phase with the child selected is
  `ReadyToStepAt 0 true s`, and `ReadyToStep.readyToStepCore` projects it.
* `engine`: the child runs `/engine` (`childExecutable s tid = some 4`), excluded.
* `engineExit`, `loaderDeath`, `killed`, `reporterExit`: no resumable context
  (`taskResume? = none`), but a selected `.user` task has one.
* `retired`: the task is gone.

`ChildProcessor` at setup and reporter states comes from `PathState.cpu`, the one
premise `LiveProcessor`.
-/

namespace ProvableZdr.Gate.Proof.Sub.ChildAssembly
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86Proofs Extra Extra.ChildTrack
open ProvableZdr.Gate.Proof.Sub.ChildExecPath

/-- A selected `.user` child with `ChildProcessor` is ready to step. -/
theorem core_of_processor {s : KernelState} {tid : Tid} {t : Task} (cpu : ChildProcessor s tid)
    (current : s.external.current = some tid) (found : s.external.task? tid = some t)
    (user : t.phase = .user) : ReadyToStepCore s := by
  have th := cpu.thread t found
  rw [user] at th
  have ready : ReadyToStepAt 0 true s := th current
  exact
    letI : X86.Machine.Bindings := LinuxUserProofs.Platform.Profile.bindings 0
    letI : X86.Helpers.Translate_Linear_To_Physical.Semantics KernelData :=
      ⟨LinuxUser.Machine.Platform.translate (pageFaultPresent := true)⟩
    letI : X86.Helpers.Handle_Vectored_Event.Semantics KernelData :=
      ⟨LinuxUser.Machine.Platform.deliver⟩
    letI := LinuxUserProofs.memoryModel 0 true
    ReadyToStep.readyToStepCore ready

/-- A selected `.user` task has a resumable context. -/
theorem resume_of_user {s : KernelState} {tid : Tid} {t : Task}
    (current : s.external.current = some tid) (found : s.external.task? tid = some t)
    (user : t.phase = .user) : taskResume? s tid ≠ none := by
  simp [taskResume?, found, user, current]

/-- `RunCoreChild` at a state with its source facts. -/
theorem run_core_child_srcFromSource (live : Extra.EngineReplay.Src.LiveProcessorSrc) {h : List Edge} {s : KernelState} {w : Cursor}
    {tid : Tid} {t : Task} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (current : s.external.current = some tid) (child : tid ≠ pid1)
    (gate : childExecutable s tid ≠ some 4) (found : s.external.task? tid = some t)
    (user : t.phase = .user) : ReadyToStepCore s := by
  obtain ⟨pre, f, tail, p, ph, cut, birth, alive, walk⟩ :=
    incarnation src.extra.childTrack inv.endpoint.refined.lifetime.domain child found
  have inside : ¬ Outside s tid := by
    intro outside
    rcases outside t found with image | ⟨work, exiting⟩
    · exact gate image
    · cases user.symm.trans exiting
  have held := walk.last
  cases ph with
  | setup j => exact core_of_processor (live inv src child cut birth alive walk trivial inside) current found user
  | reporter j =>
    exact core_of_processor (live inv src child cut birth alive walk trivial inside) current found user
  | engine => exact (gate held.2).elim
  | engineExit | loaderDeath | killed | reporterExit =>
    exact (resume_of_user current found user held.2).elim
  | retired => rw [held.2] at found; cases found

/-- `RunCoreChild` (`Extra.EngineReplay`), spelled out:
an accepted `.run` step has the selected task in user execution (`Engine.step`'s `.run` arm rejects
otherwise). -/
theorem run_core_child_replayFromSource (live : Extra.EngineReplay.Src.LiveProcessorSrc) :
    ∀ {h s w i u es tid}, Invariant installed h s w → SourceFacts h s → s.external.current = some tid →
      tid ≠ pid1 → childExecutable s tid ≠ some 4 → Engine.step P s (.run i) = .next u es →
      X86Proofs.ReadyToStepCore s := by
  intro h s w i u es tid inv src current child gate step
  obtain ⟨owner, _⟩ : ∃ owner, s.external.userExecution? tid = some owner := by
    cases hx : s.external.userExecution? tid with
    | none => simp [Engine.step, current, hx] at step
    | some owner => exact ⟨owner, rfl⟩
  have user : owner.task.phase = .user := by
    have isUser : owner.task.phase.isUser = true := owner.user
    generalize owner.task.phase = ph at isUser ⊢
    cases ph <;> simp_all [Task.Phase.isUser]
  exact run_core_child_srcFromSource live inv src current child gate (TaskAt.lookup owner.toTaskAt) user

end ProvableZdr.Gate.Proof.Sub.ChildAssembly
