import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.ReturnIngress
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.EngineInput

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
open Spec Spec.Gate LinuxUser LinuxUserProofs

theorem EngineInput.transfer {s caller tid pipe answers r task}
    (mi : MachineInv s) (old : EngineInput s tid pipe)
    (call : KernelData.PendingSyscall s.external caller)
    (member : (Engine.syscallNumber call.entry.context).toNat ∈ [0,1,19,20])
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r)
    (found : r.kernel.task? tid = some task) : EngineInput {s with external := r.kernel} tid pipe := by
  have subset : [0,1,19,20] ⊆ closedReplyNumbers := by decide
  have kept := (Handlers.closed (Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions)
    mi.sockets (KernelFrame.callerTargets mi call) (KernelFrame.ioctlSite mi call) (subset member) ran).1.replied
  obtain ⟨b,atB,space,table,_⟩ := kept.tasks tid task found
  apply old.ofFilesKept ⟨old.image.1,(childExecutable_of_task kept.exe found atB space).trans old.image.2⟩ _ kept.files
  intro e before
  obtain ⟨a,row,slot⟩ := KernelFrame.resolved_iff.mp before
  cases Option.some.inj (row.symm.trans atB)
  apply KernelFrame.resolved_iff.mpr
  exact ⟨task,found,table ▸ (KernelFrame.descriptor_transfer mi call member ran).entries _ _ _ slot⟩

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
