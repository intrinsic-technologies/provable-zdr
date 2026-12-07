import ProvableZdr.Gate.Proof.Files.History

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases
open Spec Spec.Gate LinuxUser LinuxUserPrelude

/-- Inode 6 retains its regular marker metadata and known contents along every
accepted history. The file contract allows only inode 7 to change. -/
theorem markerReadFile {h s w} (inv : Invariant installed h s w) :
    s.external.fileSystem.metadata.get? 6 = some (metadata .regular 0o444) ∧
    ∃ size ps, s.external.fileSystem.contents.get? 6 = some (.known size ps) := by
  have hist {g t} (r : Reached installed g t) (files : ∀ e ∈ g, OnlyModelFile e) :
      t.external.fileSystem.metadata.get? 6 = some (metadata .regular 0o444) ∧
      ∃ size ps, t.external.fileSystem.contents.get? 6 = some (.known size ps) := by
    induction r with
    | boot _ loaded =>
      rw [(Files.boot_files loaded).1]
      exact ⟨rfl,_,_,rfl⟩
    | @snoc pre before d after es prior step ih =>
      obtain ⟨md,size,ps,cs⟩ := ih (fun e mem => files e (List.mem_append_left _ mem))
      obtain ⟨_,_,_,_,_,metas,contents,_⟩ := files ⟨before,d,after,es⟩ (by simp)
      exact ⟨(metas 6 (by decide)).symm.trans md,size,ps,(contents 6 (by decide)).symm.trans cs⟩
  exact hist inv.reached fun e mem => (inv.edges e mem).files

end ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases
