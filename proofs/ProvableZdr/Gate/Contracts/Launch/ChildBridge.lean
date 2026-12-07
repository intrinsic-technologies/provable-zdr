import ProvableZdr.Spec.Gate.ChildKernel
import LinuxUserProofs.Process.EngineProjection

/-! # The Spec's engine child and the upstream one

`Spec.Gate.ChildKernel` copies `Child`, `Child.keepFile`, `Child.soloTask` and `Child.kernel` from
lean-x86-proofs' `LinuxUserProofs.EngineProjection`. `up` sends a copied child to the upstream child
with the same six fields. The three definitions agree through it by `rfl`, so the gate proofs keep
using the upstream lemmas about them. -/

namespace ProvableZdr.Gate.Proof.ChildBridge
open LinuxUser

/-- The upstream child with the same fields. -/
def up (c : ProvableZdr.Spec.Gate.ChildKernel.Child) : LinuxUserProofs.EngineProjection.Child :=
  ⟨c.tid, c.task, c.process, c.space, c.descriptors, c.fs⟩

theorem keepFile_up (c : ProvableZdr.Spec.Gate.ChildKernel.Child) (reader file : OpenFileId) :
    c.keepFile reader file = (up c).keepFile reader file := rfl

theorem soloTask_up (c : ProvableZdr.Spec.Gate.ChildKernel.Child) : c.soloTask = (up c).soloTask := rfl

theorem kernel_up (c : ProvableZdr.Spec.Gate.ChildKernel.Child) (k : KernelData) (parent : ProcessId)
    (reader : OpenFileId) (input output : PipeId) :
    c.kernel k parent reader input output = (up c).kernel k parent reader input output := rfl

/-- Upstream `Child.task?_kernel`, through `up`. -/
theorem task?_kernel (c : ProvableZdr.Spec.Gate.ChildKernel.Child) (k : KernelData) (parent : ProcessId)
    (reader : OpenFileId) (input output : PipeId) (t : Tid) :
    (c.kernel k parent reader input output).task? t = if c.tid = t then some c.soloTask else none := by
  rw [kernel_up, soloTask_up]
  exact (up c).task?_kernel k parent reader input output t

end ProvableZdr.Gate.Proof.ChildBridge
