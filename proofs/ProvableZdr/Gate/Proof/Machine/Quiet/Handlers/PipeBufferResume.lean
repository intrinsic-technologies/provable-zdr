import ProvableZdr.Gate.Proof.Machine.Quiet.Handlers.PipeBufferSteps
import ProvableZdr.Gate.Proof.Machine.Quiet.Handlers.PipeBufferWrite
import ProvableZdr.Gate.Proof.Machine.Quiet.WaitFootprint
import ProvableZdr.Gate.Proof.Sub.KfFields.SinkResume

namespace ProvableZdr.Gate.Proof.ReadTail.PipeBuffersValid
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open Quiet.Handlers Sub.KfFields

set_option maxHeartbeats 1000000 in
private theorem interruptWrite (file : OpenFileId) (written : Nat) :
    Quiet.Handlers.Walk.Act Sub.CatalogFrames.PipesEq (Pipe.interruptWrite file written) := by
  apply Quiet.Handlers.Walk.Act.of_from
  intro k
  unfold Pipe.interruptWrite
  repeat' hwalk

/-- A retry may consume or append bytes. Recording its result and releasing held
descriptions preserves the remaining pipe buffers. -/
theorem resume {s u : KernelState} {tid answers events} (mi : MachineInv s)
    (step : Engine.step P s (.resume tid answers) = .next u events)
    (valid : PipeBuffersValid s.external) : PipeBuffersValid u.external := by
  obtain ⟨_, facts⟩ := mi.procs
  have ready := Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions
  obtain ⟨_, ran, kernel⟩ := Contracts.Sink.resume_run_result step
  obtain ⟨_, m, task, entry, wait, pre, _, pipesAfter, found, blocked, trace, _, pipesBefore⟩ :=
    SinkResume.trace_pipes ready mi.sockets (facts.waits tid) ran
  have gate := facts.waits tid task entry wait found blocked
  obtain @⟨op, ctx, mid, out, committed, es, chosen, start, body, record, release⟩ := trace
  have readyCtx : Files.DeliveryReady ctx.kernel := by
    rw [start]
    exact SinkResume.started_ready (by simpa only [KernelData.task?, pre.tasks] using found)
      ((Handled.of_quiet pre).ready ready)
  have before : PipeBuffersValid ctx.kernel := valid.congr (by rw [start]; exact pipesBefore)
  have finish (ok : PipeBuffersValid mid.kernel) : PipeBuffersValid u.external := by
    have same : committed.pipes = mid.kernel.pipes := by cases record <;> rfl
    apply PipeBuffersValid.congr (kernel ▸ pipesAfter)
    exact of_sub (PipesSub.releaseOpenFilesChecked release) (ok.congr same)
  cases wait with
  | pipeWrite f b n done | pipeWritev f bs n done =>
    apply finish
    cases chosen <;> rename_i eq <;> cases eq
    · exact before.congr (interruptWrite _ _ body)
    · exact PreservesBuffers.resumeWrite _ _ _ _ readyCtx body before
  | pipeRead _ _ _ | pipeReadv _ _ _ =>
    apply finish
    cases chosen <;> rename_i eq <;> cases eq
    · exact before.congr (SinkResumeRead.interruptRead_pipes body)
    · exact PreservesBuffers.resumeRead _ _ _ body before
  | socket sw =>
    apply finish
    cases sw with
    | vsock vw =>
      cases vw with
      | connect _ =>
        cases chosen <;> rename_i eq <;> cases eq <;>
          exact before.congr (SinkResumeVsock.pe_resumeConnect _ _ body)
      | send _ | receive _ =>
        cases chosen <;> rename_i eq <;> cases eq <;>
          exact before.congr (SinkResumeVsock.resumeTransfer _ _ _ readyCtx body).2
  | child _ _ _ | pause | sleep _ =>
    apply valid.congr
    exact (Quiet.Retry.keptDescriptions step mi.pid1.noKvm
      (.inl (by simp only [Quiet.edgeFootprint, found, Option.bind_some, Task.heldWait, blocked]; rfl))).1
  | _ => exact gate.elim

end ProvableZdr.Gate.Proof.ReadTail.PipeBuffersValid
