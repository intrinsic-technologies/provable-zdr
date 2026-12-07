import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointReadObligations
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointCallTrace
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointNoHeapObserve
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointNoHeapWrites
import ProvableZdr.Llama2c.Parts.Checkpoint.MmapObligations.Reply

namespace ProvableZdr.Llama2c.Parts.Checkpoint
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Composition Composition.Concrete Composition.CallLegs Img Musl.Stdio Musl.Stdio.Interior
open Llama2c.ReadCheckpoint Llama2c.ReadCheckpoint.CheckpointClosure Llama2c.ReadCheckpoint.CheckpointReadObligations
open Llama2c.ReadCheckpoint.CheckpointSeekReply Llama2c.ReadCheckpoint.CheckpointCallTrace

open ReaderMmap

/-- The reader chain supplies the entry frame and call witnesses. -/
theorem checkpointMmapObligations {l : Composition.Launch} :
    Llama2c.ReadCheckpoint.CheckpointReadObligations.checkpointMmapObligationsType l := by
  intro ds0 H0 a v ds x t outer frame pre _ regs entry
  obtain ⟨walk,unlocked⟩ := walks frame pre regs entry
  have file := sourceFile frame pre
  have noExit : ∀ u rs, ¬ mmapSpec.exit a l.tid u rs := fun _ _ h => h
  constructor
  · intro p y z d k acc inside _ rank physical kernel ret go
    have facts : CheckpointWalkStep.Facts l y.machine := ⟨physical.1, physical.2, kernel⟩
    suffices h : CheckpointWalkStep.Facts l z.machine from ⟨⟨h.1, h.2.1⟩, h.2.2⟩
    by_cases hr : ∃ a, d = .reply a
    · obtain ⟨a, rfl⟩ := hr
      have cls := replyOfRank rank go
      cases rank with
      | pending _ call _ _ => exact replyFacts pre file call.pending facts go cls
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
      have cls := replyOfRank (a := a) (.pending keep call every resume) go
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
      have cls := replyOfRank rank go
      cases rank with
      | pending _ call _ _ => exact replyObserved pre call.pending kernel.quiet.current cls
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
      obtain ⟨_, _, ⟨_, _, made, _⟩, _⟩ := (replyOfRank (a := a) (.pending keep call every resume) go).packet
      exact PendingReadOpen.of_madeCall_other made (by decide)
  · intro p y k acc _ _ rank _ _
    cases rank with
    | running _ run _ _ =>
      obtain ⟨_, found, user⟩ := run.user
      exact PendingCallAllowed.of_user found user
    | pending keep call every resume =>
      obtain ⟨answers, z, go⟩ := (every _ _ _ call).some
      exact replyCalls pre (replyOfRank (a := a) (.pending keep call every resume) go)

end ProvableZdr.Llama2c.Parts.Checkpoint
