import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointOffset
import ProvableZdr.Llama2c.ReadCheckpoint.HeaderSource
import ProvableZdr.Spec.Llama2c.Statements

namespace ProvableZdr.Llama2c.ReadCheckpoint
open LinuxUser

theorem checkpointRefillLaunch {s tid body model tokenizer}
    (files : Spec.Llama2c.Files s tid body model tokenizer) :
    RegularTmpfs s.external.fileSystem model ∧
    ∃ pages, FileImage s.external model pages (Spec.Llama2c.ckptBytes body) := by
  obtain ⟨md,pages,found,reg,tmp,_,_,_,_,_,_,_,_,_,_,contents,_,whole⟩ :=
    files.regular _ _ (.inl ⟨rfl,rfl⟩)
  exact ⟨⟨md,found,reg,tmp⟩,pages,FileImage.ofWholeRead contents whole⟩

end ProvableZdr.Llama2c.ReadCheckpoint
