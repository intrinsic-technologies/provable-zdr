import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointReadObligations
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointCallTrace
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointNoHeapObserve
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointNoHeapWrites
import ProvableZdr.Llama2c.Parts.Checkpoint.OpenObligations.Reply

namespace ProvableZdr.Llama2c.Parts.Checkpoint
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Composition Composition.Concrete Composition.CallLegs Img Musl.Stdio Musl.Stdio.Interior
open Llama2c.ReadCheckpoint Llama2c.ReadCheckpoint.CheckpointClosure Llama2c.ReadCheckpoint.CheckpointReadObligations
open Llama2c.ReadCheckpoint.CheckpointSeekReply Llama2c.ReadCheckpoint.CheckpointCallTrace

open OpenObligations

/-- The reader chain supplies the entry frame and call witnesses. -/
theorem checkpointOpenObligations {l : Composition.Launch} :
    Llama2c.ReadCheckpoint.CheckpointReadObligations.checkpointOpenObligationsType l := by
  intro ds0 H0 c v ds x t outer frame pre flags path regs extra entry
  rcases c with ⟨c1, c2⟩
  obtain ⟨rfl, rfl⟩ : v = c1 ∧ c2 = x.machine.external := ⟨pre.1, pre.2.1.symm⟩
  obtain ⟨env⟩ := room frame extra entry.running.current path
  have fs : x.machine.external.fileSystem = l.initial.external.fileSystem :=
    frame.kernel.fileSystem
  have apart : Apart x.machine.external (word v 7) 8
      (Musl.wrapperFrame v Musl.openDepth).1 Musl.openDepth :=
    pathApart frame regs path
  obtain ⟨walk, unlocked⟩ := walks frame pre env fs flags apart regs entry
  have noExit : ∀ u rs, ¬ openSpec.exit (v, x.machine.external) l.tid u rs := fun _ _ h => h
  constructor
  · intro p y z d k acc inside _ rank physical kernel ret go
    have facts : CheckpointWalkStep.Facts l y.machine := ⟨physical.1, physical.2, kernel⟩
    suffices h : CheckpointWalkStep.Facts l z.machine from ⟨⟨h.1, h.2.1⟩, h.2.2⟩
    by_cases hr : ∃ a, d = .reply a
    · obtain ⟨a, rfl⟩ := hr
      have cls := replyOfRank pre env fs flags apart rank go
      cases rank with
      | pending _ call _ _ => exact replyFacts call.pending facts go cls
      | running _ run _ _ =>
        obtain ⟨_, found, user⟩ := run.user
        rw [vm_reject (engine_reply_user a run.current found user)] at go
        cases go
    · exact CheckpointWalkStep.rankStep CheckpointNoHeapWrites.checkpointNoHeapWrites
        walk inside rank noExit facts ret (fun a h => hr ⟨a, h⟩) go
  · intro p y k acc _ _ rank physical _
    cases rank with
    | running _ run _ _ => exact PipeRow.ofUser physical.2 run.user
    | pending keep call every resume =>
      obtain ⟨answers, z, go⟩ := (every _ _ _ call).some
      have cls := replyOfRank pre env fs flags apart (.pending keep call every resume) go
      exact ⟨physical.2, fun e h => (notPipe call.pending cls e h).elim⟩
  · intro p y z d k acc inside _ rank _ kernel _ go
    cases d with
    | run i =>
      cases rank with
      | running ag run _ _ =>
        exact CheckpointNoHeapObserve.checkpointNoHeapRunObserved ag run
          ((walk.location inside).running run).fn (unlocked inside run) i
      | pending _ call _ _ =>
        rcases call.pending.any call.agrees (.run i) with rej | ⟨bad, _⟩ | ⟨_, bad⟩ |
          ⟨_, _, bad, _⟩ | ⟨_, bad, _⟩ | ⟨_, _, bad, _⟩ | ⟨_, bad, _⟩
        · rw [rej] at go; cases go
        all_goals contradiction
    | reply a =>
      have cls := replyOfRank pre env fs flags apart rank go
      cases rank with
      | pending _ call _ _ => exact replyObserved flags call.pending kernel.quiet.current cls
      | running _ run _ _ =>
        obtain ⟨_, found, user⟩ := run.user
        rw [vm_reject (engine_reply_user a run.current found user)] at go
        cases go
    | _ => simp [Observed, Composition.callAt, Composition.decodeAt]
  · intro _ _ _ _ _ _ _ _ rank _ _ go _
    exact rankReplyArmed rank go
  · intro _ _ inside
    exact (checkpointNoHeap_siteFacts walk inside).2
  · intro _ _ inside
    exact (checkpointNoHeap_siteFacts walk inside).1
  · intro p _ _ _ inside _ _
    exact ⟨frame.outside.travel ⟨p, rfl⟩ (walk.noEntry checkpointNoHeapClosure_excludesHeap inside),
      walk.notHeapEntry checkpointNoHeapClosure_excludesHeap inside⟩
  · intro p y k acc _ _ rank _ _
    cases rank with
    | running _ run _ _ =>
      obtain ⟨_, found, user⟩ := run.user
      exact PendingReadOpen.of_user found user
    | pending keep call every resume =>
      obtain ⟨answers, z, go⟩ := (every _ _ _ call).some
      obtain ⟨_, _, ⟨_, _, made, _⟩, _, _⟩ :=
        replyOfRank pre env fs flags apart (.pending keep call every resume) go
      exact PendingReadOpen.of_madeCall_other made (by decide)
  · intro p y k acc _ _ rank _ _
    cases rank with
    | running _ run _ _ =>
      obtain ⟨_, found, user⟩ := run.user
      exact PendingCallAllowed.of_user found user
    | pending keep call every resume =>
      obtain ⟨answers, z, go⟩ := (every _ _ _ call).some
      obtain ⟨_, _, ⟨_, rfl, made, _⟩, _, named⟩ :=
        replyOfRank pre env fs flags apart (.pending keep call every resume) go
      refine PendingCallAllowed.of_madeCall made fun args same => ?_
      subst same
      have ro : (Musl.openArguments v).arg2 = Spec.Llama2c.openFlagsRO := by
        change BitVec.signExtend 64 ((v[6].get 64).setWidth 32 ||| LinuxUser.Syscalls.Files.OpenFlags.O_LARGEFILE) = _
        have f : v[6].get 64 = 0 := flags
        rw [f]; decide
      refine ⟨?_, fun _ => named⟩
      rw [show LinuxUser.Syscalls.Files.Open.number.toNat = 2 from rfl]
      simp [Spec.Llama2c.argsOk, Spec.Llama2c.SYS_read, Spec.Llama2c.SYS_write, Spec.Llama2c.SYS_open, ro]

end ProvableZdr.Llama2c.Parts.Checkpoint
