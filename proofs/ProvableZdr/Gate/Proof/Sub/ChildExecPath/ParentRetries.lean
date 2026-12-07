import ProvableZdr.Gate.Proof.Sub.ChildExecPath.RetryGrowth
import ProvableZdr.Gate.Proof.Sub.ChildExecPath.ParentPipe
import ProvableZdr.Gate.Proof.Sub.ChildExecPath.ParentVsock
import ProvableZdr.Gate.Proof.Sub.ChildExecPath.ParentTime

namespace ProvableZdr.Gate.Proof.Sub.ChildExecPath
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls KernelFrame

set_option maxHeartbeats 1400000 in
private theorem chosen {k : KernelData} {task e w op} (gate : GateWait w)
    (pick : Resume.ChosenBody pid1 task e w op) : ParentAction (ParentState k) op := by
  cases w <;> try exact False.elim gate
  case socket w =>
    cases w <;> try exact False.elim gate
    rename_i wait
    cases wait <;> cases pick <;> rename_i eq <;> cases eq <;>
      first | apply ParentState.socketResumeConnect | apply ParentState.socketResumeTransfer
  case pipeRead | pipeReadv | pipeWrite | pipeWritev =>
    cases pick <;> rename_i eq <;> cases eq <;>
      first | apply ParentState.pipeResumeRead | apply ParentState.pipeInterruptRead
            | apply ParentState.pipeResumeWrite | apply ParentState.pipeInterruptWrite
  case child =>
    cases pick <;> rename_i eq <;> cases eq <;> first | apply ParentAction.ret | apply ParentState.wait_resume
  case pause => cases pick <;> rename_i eq <;> cases eq <;> apply ParentAction.ret
  case sleep =>
    cases pick <;> rename_i eq <;> cases eq <;> first | apply ParentState.sleep_interrupt | apply ParentState.sleep_retry

/-- Any accepted retry of PID 1, including a collecting wait4, partial socket
transfer or interrupted pipe write, preserves child page tables and private bytes. -/
theorem parent_resume_memory {s u : KernelState} {answers es} (mi : MachineInv s) (pk : PrefixData s.external)
    (step : Engine.step P s (.resume pid1 answers) = .next u es) : ParentMemory s.external u.external := by
  obtain ⟨_,_,task,e,wait,_,_,row,phase,_⟩ := (KernelFrame.resume mi step).trace
  exact ParentRetry.growing mi pk row phase (chosen (pk.waits _ _ _ _ row phase)) step

end ProvableZdr.Gate.Proof.Sub.ChildExecPath
