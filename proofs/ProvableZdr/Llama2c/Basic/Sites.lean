import ProvableZdr.Llama2c.Img.SiteData
import ProvableZdr.Llama2c.Img.Image
import LinuxUserProofs.VM.Engine

/-! Proof obligations for the frozen image. A cut may follow other instructions
in the same block. Exclude the cut's instruction address on the executed path. -/
namespace ProvableZdr.Llama2c

open X86Proofs.VM LinuxUser

def AvoidsCut (t : Thread KernelData) : Prop :=
  ∀ site ∈ Img.cutSites, t.nextAddr Img.image ≠ some site.pc

/-- The site admits the RIP computed by the machine operand. An empty target list
requires the caller to show that the transfer cannot execute. -/
def DeclaredTarget (site target : BitVec 64) : Prop :=
  ∃ names, (site, names) ∈ Img.indirectSites ∧ ∃ name ∈ names, Img.link name = target

set_option maxRecDepth 8192 in
theorem cutSites_length : Img.cutSites.length = 141 := rfl
theorem indirectSites_length : Img.indirectSites.length = 32 := rfl

set_option maxRecDepth 8192 in
/-- Every allowed target names a function in the full image. -/
theorem declaredNamesPresent :
    Img.indirectSites.all (fun site =>
      site.2.all (fun name => Img.entries.any (fun entry => entry.fn.name == name))) = true := by
  decide +kernel

end ProvableZdr.Llama2c
