import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.SeedCredsKernelReturn
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.SeedCredsKernelWait
import ProvableZdr.Gate.Proof.Sub.KfFields.CleanupStores
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Notify


namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.SeedCreds.Kernel
open Sub.KfFields
open Sub.KfFields.Pid1Credentials (retarget beginThread groupExit)
open Spec Spec.Gate LinuxUser LinuxUserProofs KernelFrame

theorem startAt (q : Tid) {s u : KernelState} {tid addr answers es r} {ctx : Machine.ThreadContext}
    (mi : MachineInv s)
    (ran : Syscalls.run s.external answers (Syscalls.Clone.start addr) (Engine.cpuInfo P) = .ok r)
    (done_ : Engine.deliverSignals P {ctx.installUser s with
      external := r.kernel.modifyTask tid fun t => {t with phase := .user}} tid r.events = .next u es) :
    KeptAt q s.external u.external := by
  have ready := Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions
  have held := Walk.run_action (Walk.cloneStart addr) ran
  exact Eq.trans (deliveryAt q ((held.started tid).2 ready) done_)
    (Eq.trans (modifiedAt q _ tid _ (fun _ => rfl)) (of_tasks_at q (StartFields.tables ran).1))

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.SeedCreds.Kernel
