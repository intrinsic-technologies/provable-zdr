import ProvableZdr.Gate.Proof.Sub.Pid1Entries.CatalogTables
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.CatalogStreamIO

namespace ProvableZdr.Gate.Proof.Pid1Entries.FsContexts.Catalog
open Spec Spec.Gate LinuxUser LinuxUserProofs Syscalls

theorem ioDispatch {s : KernelState} {nr raw answers cpu result} {op : RawArguments → SysM Outcome}
    (mi : MachineInv s) (site : catalog.lookup nr = some (fun a => growingStacks (op a)))
    {target : KernelData → Prop} (initial : target s.external)
    (grow : ∀ k id start n perm kind, target k → target (StackGrowth.grow k id start n perm kind))
    (body : ∀ {c last : Context} {out}, target c.kernel → RetryIO.StateAt c.kernel c.kernel →
      (op raw).run c = .ok (out, last) → Same c.kernel last.kernel)
    (ran : Syscalls.execute s.external nr raw answers cpu = .ok result) : Same s.external result.kernel := by
  apply dispatch_table site _ ran
  intro last out wrapped
  apply KernelFrame.stack_retries (Q := fun _ k => Same s.external k) _ wrapped
  intro c next value grows accepted
  have first : RetryIO.StateAt s.external s.external :=
    ⟨rfl, Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions, mi.sockets⟩
  have prior := grows.induct_state (A := RetryIO.StateAt s.external) first (by
    intro k id start n region _ held
    unfold StackGrowth.grow
    split <;> exact ⟨held.1, ⟨held.2.1.root, held.2.1.init, held.2.1.actions⟩, held.2.2⟩)
  have relevant := grows.induct_state (A := target) initial
    (fun k id start n region _ held => grow k id start n region.permissions region.kind held)
  exact (body relevant ⟨rfl, prior.2⟩ accepted).trans prior.1

end ProvableZdr.Gate.Proof.Pid1Entries.FsContexts.Catalog
