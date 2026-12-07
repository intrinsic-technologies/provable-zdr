import ProvableZdr.Gate.TraceProofs.DescriptorAliases
import ProvableZdr.Gate.Proof.Invariant
import ProvableZdr.Spec.Gate.Projection

/-! Recover the engine's descriptor alias relation at the two concrete launch states. -/
namespace ProvableZdr.Gate.Proof.Frame
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser

/-- The standalone deployment duplicates the output slot into stderr. -/
theorem deployed_fd_aliases {elf solo tid lim root sys user nrOpen body ports}
    (launch : Llama2c.LaunchFor elf solo tid (Llama2c.deployment lim root sys user nrOpen)
      lim body sys user ports) :
    ∃ task table, solo.external.task? tid = some task ∧
      solo.external.fileTable? task.fileTable = some table ∧ EngineFdAliases table := by
  obtain ⟨task,table,found,atTable,copy,_⟩ := launch.descriptorView
  have rows : table.descriptors.toList = [(0,⟨0,false⟩),(1,⟨1,false⟩),(2,⟨1,false⟩)] := by
    apply copy.trans
    change (Llama2c.descriptors.descriptors.filter (fun _ e => !e.closeOnExec)).toList = _
    rw [Std.TreeMap.toList_filter]
    rfl
  exact ⟨task,table,found,atTable,EngineFdAliases.stdio (by decide : (0 : OpenFileId) ≠ 1) rows⟩

end ProvableZdr.Gate.Proof.Frame
