import ProvableZdr.Gate.Proof.Files.ModelCreatedHistory
import ProvableZdr.Gate.Proof.Files.MetadataEdge
import ProvableZdr.Gate.Proof.Machine.EngineForkHistory

namespace ProvableZdr.Gate.Proof.Sub.KfFields
open Spec Spec.Gate LinuxUser

/-- Every outstanding fork has a monitor attempt. Its creating open installed inode 7,
and the metadata for that inode survives even if the parent subsequently truncates it. -/
theorem modelPresent_of_outstanding {h s w tid} (inv : Invariant installed h s w)
    (child : outstandingChild h = some tid) : Files.modelPresent s.external := by
  obtain ⟨_,_,pre,fork,tail,i,q,_,_,cut,_,_,_,_,attempt,_⟩ := ChildFds.engine_fork_origin inv child
  have valid : (monAt installed (pre ++ [fork])).valid = true := by
    apply Launch.monAt_valid_prefix _ _ tail
    simpa [cut] using inv.endpoint.monitor
  obtain ⟨j,created,_,pos,good⟩ := Files.created_of_attempt valid attempt
  have full : h[j]? = some created := by
    have expand : h = (pre ++ [fork]) ++ tail := by simp [cut]
    rw [expand,List.getElem?_append_left (List.getElem?_eq_some_iff.mp pos).1]
    exact pos
  exact Files.present_history inv.reached (Files.metadata_edge_of_invariant inv).1
    ⟨created,List.mem_of_getElem? full,Files.good_present inv full good⟩

/-- A missing inode-7 contents entry excludes a gate child, including an unreaped group. -/
theorem domain_of_model_absent {h s w} (inv : Invariant installed h s w) (mi : MachineInv s)
    (missing : s.external.fileSystem.contents.get? 7 = none) : ProcessDomain s.external none := by
  cases tracked : outstandingChild h with
  | none => exact tracked ▸ inv.endpoint.refined.lifetime.domain
  | some tid =>
    obtain ⟨md,found⟩ := Option.isSome_iff_exists.mp (modelPresent_of_outstanding inv tracked)
    have present := mi.file7.metadataContents md found
    rw [missing] at present
    contradiction

end ProvableZdr.Gate.Proof.Sub.KfFields
