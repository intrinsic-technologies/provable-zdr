import ProvableZdr.Gate.Contracts.Launch.DeadlinesPrepBody

namespace ProvableZdr.Gate.Proof.Sub.HandlerWalks
open Spec Spec.Gate LinuxUser CryptoBridge
open ProvableZdr.Gate.Proof.Launch (PrepStage Pipe2Which PendingPipe2 PendingPipeWrite PendingPipeClose
  PipesState)

/-- Source states with an outstanding PendingPipe2.call in the prepare routine. The pipe2
case retains the PendingPipe2.slot, including the prior pipe evidence for slots two and three. -/
inductive PreparePending (h : List Edge) (s : KernelState) : Prop
  | pipe2 (which : Pipe2Which) (pending : PendingPipe2 which.fildes which.retPC s)
      (prior : which.priorMon h s)
  | write (input : PipeId) (fd : Nat) (count : BitVec 64) (pipes : PipesState h 3 input)
      (pending : PendingPipeWrite input fd count s)
  | close (input : PipeId) (fd : Nat) (pipes : PipesState h 3 input)
      (pending : PendingPipeClose input fd s)

/-- A preparation stage whose caller has left user execution holds one of the three pending calls. -/
theorem pending_of_stage {h s} (st : PrepStage h s) (saved : ¬Solo pid1 s) :
    PreparePending h s := by
  cases st with
  | pipes p =>
    cases p with
    | inPipe2Pending which _ pend prior => exact .pipe2 which pend prior
    | prePipe1 solo | inMemset1 solo | inPipe2Pre _ solo | inPipe2Ret _ solo
    | postPipe _ solo | inMemset2 solo => exact (saved solo).elim
  | format p => cases p with
    | f1 x => exact (saved x.solo).elim
    | f2 x => exact (saved x.solo).elim
  | inWritePending _ data =>
    obtain ⟨id, fd, count, pipes, pend⟩ := data
    exact .write id fd count pipes pend
  | inClosePending _ data =>
    obtain ⟨id, fd, pipes, pend⟩ := data
    exact .close id fd pipes pend
  | writeSetup p | postWrite _ p | wipeClose _ p | toClock p => exact (saved p.solo).elim
  | inWritePre solo | inWriteRet _ solo | inClosePre solo | inCloseRet solo => exact (saved solo).elim

end ProvableZdr.Gate.Proof.Sub.HandlerWalks
