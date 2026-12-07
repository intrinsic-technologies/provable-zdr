import ProvableZdr.Spec.Gate.Projection
import LinuxUserProofs.Process.CheckpointPages
import LinuxUserProofs.VM.FileWriteFrame
import LinuxUserProofs.Process.EngineProjection

/-! Initialize the symmetry of the checkpoint's physical pages before the engine maps them. -/
namespace ProvableZdr.Gate.FrameProofs
open ProvableZdr.Spec ProvableZdr.Spec.Gate

open LinuxUser LinuxUserProofs.EngineProjection LinuxUserProofs.VM

/-- The launch names the checkpoint pages and observes every byte up to its EOF. -/
theorem checkpoint_launch_pages {s tid body m t} (files : Llama2c.Files s tid body m t) :
    let bytes := Llama2c.ckptBytes body
    ∃ ps : FilePageMap, s.external.fileSystem.contents.get? m = some (.known bytes.length ps) ∧
      (∀ i < BackingStore.pageCount bytes.length, (ps.get? i).isSome = true) ∧
      FileContents.read (.known bytes.length ps) s.external.backing 0 bytes.length = some bytes := by
  intro bytes
  obtain ⟨_,ps,properties⟩ := files.regular m bytes (.inl ⟨rfl,rfl⟩)
  refine ⟨ps,?_⟩
  first | exact properties.2.2.2.2.2.2.2.2 | exact properties.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem checkpoint_dense_read {s tid body m t}
    (files : Llama2c.Files s tid body m t) {ps : FilePageMap}
    (row : s.external.fileSystem.contents.get? m = some (.known (Llama2c.ckptBytes body).length ps)) :
    (∀ i < BackingStore.pageCount (Llama2c.ckptBytes body).length, (ps.get? i).isSome = true) ∧
    FileContents.read (.known (Llama2c.ckptBytes body).length ps) s.external.backing 0
      (Llama2c.ckptBytes body).length = some (Llama2c.ckptBytes body) := by
  obtain ⟨_,contents,dense,read⟩ := checkpoint_launch_pages files
  have same := FileContents.known.inj (Option.some.inj (row.symm.trans contents))
  exact same.2 ▸ ⟨dense,read⟩

end ProvableZdr.Gate.FrameProofs
