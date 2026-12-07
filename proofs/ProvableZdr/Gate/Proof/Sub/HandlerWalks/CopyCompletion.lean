import ProvableZdr.Gate.Proof.Sub.HandlerWalks.CopyStorage
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Reply

namespace ProvableZdr.Gate.Proof.Sub.HandlerWalks
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls Contracts

/-- Normal completion cannot change the memory relation established by the syscall
body. Both its stages preserve the address-space ID of a surviving PID 1. -/
theorem copy_layout_of_reply {h s w u es a} {r : Syscalls.Result} (inv : Invariant installed h s w)
    (mi : MachineInv s) (finish : Engine.completeSyscall P s pid1 r = .next u es)
    (handled : Handled s.external r.kernel) (normal : Walk.NoRestore r.outcome)
    (copied : CopyMemory s.external r.kernel) :
    Control.ImageLayout (h ++ [⟨s,.reply a,u,es⟩]) u ∧ Control.PrivateBacking u ∧ Control.PrivateWrites u.external := by
  have ready := handled.ready (Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions)
  have completion := KernelFrame.completion ready normal.1 finish
  have stored := completion.stored (mi.childCalls.rseq.of_replied (u := {s with external := r.kernel}) handled.replied)
  apply CopyMemory.layout (e := ⟨s,.reply a,u,es⟩) inv (copied.trans (.same stored.spaces stored.backing completion.files.filesystem))
  intro task found
  obtain ⟨mid,during,late⟩ := completion.child.tasks pid1 task found
  obtain ⟨before,old,space,_⟩ := handled.replied.tasks pid1 mid during
  exact late.1.trans (space.trans (inv.endpoint.refined.machine.images.taskSpace before old))

end ProvableZdr.Gate.Proof.Sub.HandlerWalks
