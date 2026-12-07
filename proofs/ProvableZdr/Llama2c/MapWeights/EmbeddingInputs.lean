import ProvableZdr.Llama2c.MapWeights.EmbeddingSite
import ProvableZdr.Llama2c.MapWeights.SiteInputs

namespace ProvableZdr.Llama2c.MapWeights
open X86Proofs X86Proofs.Lift LinuxUser LinuxUserProofs Mallocng

/-- Admission at the embedding allocation after the token descriptor has
    returned. The three prepared stores and CALL push use the same footprint
    as the intervening receipt walk. -/
theorem AtEmbedding.siteInputs {p tok H v m} (r : Ready p) (at_ : AtEmbedding p tok H v m)
    (pieces : ∀ x∈Allocation.embedding.writes v++[(word v 4-8,8)], Piece p [tok] x) :
    SiteInputs p [tok] H .embedding v m (Allocation.all.drop 2) := by
  refine ⟨at_.live,at_.callRoom r,at_.bytes,pieces,at_.sp,?_,at_.df,?_⟩
  · exact (congrArg Prod.fst at_.controls).trans r.tls
  · rw [List.map_cons,at_.kind]; rfl

end ProvableZdr.Llama2c.MapWeights
