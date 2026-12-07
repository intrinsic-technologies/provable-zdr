import ProvableZdr.Gate.Proof.Sub.KfChild.SigQuiet

namespace ProvableZdr.Gate.Proof.Sub.KfChild
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs
open ProvableZdr.Gate.Proof.KfSigkill

theorem ownerCalm_return {s u : KernelState} {owner : Tid} {r : Syscalls.Result}
    {value es} (deliveryCalm : DeliveryCalm) (ready : Files.DeliveryReady r.kernel)
    (out : r.outcome = .returns value)
    (done : Engine.completeSyscall P s owner r = .next u es) :
    CalmRow u.external owner := by
  obtain ⟨call, pending, _, exitWork, delivery⟩ :=
    completeSyscall_return_delivery out done
  let mid := Engine.resumeSyscall {s with external := r.kernel} call
    (Engine.returnFromSyscall call.entry value)
  have active : Files.DeliveryReady mid.external := by
    refine ⟨ready.root, ?_, ready.actions⟩
    change ((r.kernel.setTask owner {call.task with phase := .user}).task? pid1).map _ = _
    rw [LinuxUserProofs.task?_setTask]
    split
    · subst owner
      have old := ready.init
      rw [show r.kernel.task? pid1 = some call.task from Option.get_mem call.present] at old
      exact old
    · exact ready.init
  exact deliveryCalm P mid u owner r.events es none {} active (by simpa [mid] using delivery)

end ProvableZdr.Gate.Proof.Sub.KfChild
