import ProvableZdr.Gate.Proof.Sub.HandlerWalks.PreparePipe
import ProvableZdr.Gate.Proof.Sub.HandlerWalks.PrepareWrite

namespace ProvableZdr.Gate.Proof.Sub.HandlerWalks
open Spec Spec.Gate LinuxUser LinuxUserProofs
open Pid1OpenSites.Launch
open ProvableZdr.Gate.Proof.Launch (Pipe2Which PendingPipe2 PendingPipeClose)

/-- At the allocation of each pair there is room for its pipe in the attempt. -/
def PreparePipeRoom : Prop :=
  ∀ {h s w i q} (which : Pipe2Which), Invariant installed h s w → Prepare h s →
    PendingPipe2 which.fildes which.retPC s → Active h i q → q.pipes.size < 3

/-- The close following the write is the first close of the request input. -/
def PrepareInputOpen : Prop :=
  ∀ {h s w input fd i q}, Invariant installed h s w → Prepare h s →
    PendingPipeClose input fd s → Active h i q → q.inputClosed = false

/-- Closing the descriptor installed for the first pair releases its writer. -/
def PrepareLastWriter : Prop :=
  ∀ {h s w input fd answers u es}, Invariant installed h s w → MachineInv s → Prepare h s →
    PendingPipeClose input fd s → Engine.step P s (.reply answers) = .next u es →
    u.external.pipeHasWriter input = false

theorem preClockCalls_of_frames
    (source : ∀ {h s w}, Invariant installed h s w → SourceFacts h s)
    (low : LowPagesClearStep) (next : MachineInvStep) (starting : LaunchStarting)
    (room : PreparePipeRoom) (fresh : PrepareInputOpen) (last : PrepareLastWriter) : PreClockCalls := by
  intro h s w d u es c inv mi site step seen who prep
  obtain ⟨task,entry,saved,_,_⟩ := saved_of_call site seen who
  obtain ⟨pre,st⟩ := prepare_pending @source starting inv saved prep
  cases st with
  | pipe2 which pend _ =>
    obtain ⟨p,_⟩ := pend.call
    obtain ⟨answers,dec⟩ := prepare_reply seen who p
    change d = .reply answers at dec
    subst d
    exact prepare_pipe_call @source low next inv mi site pre which pend step (room which inv prep pend)
  | write input fd count pipes pend =>
    obtain ⟨p,_⟩ := pend.call
    obtain ⟨answers,dec⟩ := prepare_reply seen who p
    change d = .reply answers at dec
    subst d
    exact prepare_write_call @source low next inv mi site pipes pend step
  | close input fd pipes pend =>
    obtain ⟨p,_⟩ := pend.call
    obtain ⟨answers,dec⟩ := prepare_reply seen who p
    change d = .reply answers at dec
    subst d
    exact prepare_close_call @source low next inv mi site pipes pend step (fresh inv prep pend)
      (last inv mi prep pend step)

end ProvableZdr.Gate.Proof.Sub.HandlerWalks
