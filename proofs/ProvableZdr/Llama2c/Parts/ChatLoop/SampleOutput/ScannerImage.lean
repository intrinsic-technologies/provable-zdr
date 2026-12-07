import ProvableZdr.Llama2c.ChatLoop.Output.Piece
import ProvableZdr.Llama2c.Musl.Fmt.Scan.Sscanf

namespace ProvableZdr.Llama2c.Parts.ChatLoop.SampleOutput
open X86Proofs X86Proofs.CFG X86Proofs.VM LinuxUser

def scanNames : List Sym := ["chat", "sscanf", "vsscanf", "vfscanf", "__intscan", "__shgetc",
  "__shlim", "__toread", "__uflow", "memchr", "memcpy", "string_read"]

/-- A successful lookup in the scanner image selects the original linked body. -/
noncomputable def scannerImage : Image KernelData :=
  { Img.image with entry := fun f => if f ∈ scanNames then Img.image.entry f else none }

theorem scannerFunc {f F} (h : scannerImage.func f = some F) :
    f ∈ scanNames ∧ Img.image.func f = some F := by
  by_cases ok : f ∈ scanNames
  · exact ⟨ok, by simpa [Image.func, scannerImage, ok] using h⟩
  · simp [Image.func, scannerImage, ok] at h

theorem direction : Basic.Direction.ImagePasses scannerImage :=
  fun f F b body found block => Basic.Direction.frozen f F b body (scannerFunc found).2 block

end ProvableZdr.Llama2c.Parts.ChatLoop.SampleOutput
