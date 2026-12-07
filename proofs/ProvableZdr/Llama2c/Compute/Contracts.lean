import ProvableZdr.Llama2c.Basic.Contracts
import ProvableZdr.Llama2c.Compute.Quantize.Frozen
import ProvableZdr.Llama2c.Compute.Matmul.Frozen

namespace ProvableZdr.Llama2c.Compute
open X86Proofs.VM LinuxUserProofs.VM Img

/-- Install the two complete kernel specifications in the release's per-symbol table. -/
noncomputable def specs (rest : Sym → PureSpec) : Sym → PureSpec
  | "quantize" => ⟨Quantize.spec image.code place_quantize,Quantize.bound⟩
  | "matmul" => ⟨Matmul.spec image.code place_matmul,Matmul.bound⟩
  | f => rest f

theorem contracts (rest : Sym → PureSpec) (forward : (rest "forward").holds image "forward") :
    ∀ f ∈ ["quantize","matmul","forward"], (specs rest f).holds image f := by
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl|rfl
  · exact Quantize.Frozen.contract
  · exact Matmul.Frozen.contract
  · exact forward

end ProvableZdr.Llama2c.Compute
