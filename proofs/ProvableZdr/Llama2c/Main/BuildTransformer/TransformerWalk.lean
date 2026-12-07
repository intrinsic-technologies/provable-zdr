import ProvableZdr.Llama2c.Main.BuildTransformer.TransformerPath
import ProvableZdr.Llama2c.Main.BuildTransformer.TransformerEnter

namespace ProvableZdr.Llama2c.Composition.TransformerEnter
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUser.Machine LinuxUserProofs LinuxUserProofs.VM
open ProvableZdr.Llama2c Concrete Llama2c.Main

set_option maxRecDepth 18000
set_option maxHeartbeats 2400000

/-- The exact instructions get file-page and timer rules from the five
    concrete blocks followed by main and its transformer builder. -/
theorem checkedPath {l ds H s} (h : Cut.parsed.layout l s) (slot : ParsedSlot l ds H s) :
    ∃ c, LegPlans.Arguments .transformer (argsOf (ThreadContext.capture s)) s.external c ∧
      Musl.Fmt.MxDefault ((Calls.Transformer.readArgs c.args)[39].get 32) ∧ Path 35 (before s) (after c) := by
  let v := argsOf (ThreadContext.capture s)
  let outer := LegPlans.Site.transformer.frames []
  obtain ⟨c,args,_,mx,u,mid,w,seed,low,high,enter⟩ := LegPlans.prepareTransformerBlocks v s.external [] (layout h slot)
  change (LegPlans.bodyAt 16 (Img.Fn.main.b16 Img.place_main) w s.external []).blockStep Img.image =
    .ofOption (Thread.enterFn Img.image "build_transformer" c.args c.mem outer) at enter
  rw [Calls.Transformer.enter c outer] at enter
  have call := readerBlock slot args
  obtain ⟨l₁,l₂,l₃,l₄,_⟩ := localBlocks Img.place_main Img.code
  have l₅ := (localBlocks Img.place_build_transformer Img.code).2.2.2.2
  obtain ⟨f₁,f₂,f₃,f₄,f₅⟩ := fileBlocks
  have p₁ := Path.ofBlock (n := 2) Llama2c.Main.lookup (by decide : "main" ∈ ["main","build_transformer"]) rfl
    (by change (Img.Fn.main.counts 12).length = 2; decide +kernel) (by decide) f₁ l₁ seed
  have p₂ := Path.ofBlock (n := 14) Llama2c.Main.lookup (by decide : "main" ∈ ["main","build_transformer"]) rfl
    (by change (Img.Fn.main.counts 13).length = 14; decide +kernel) (by decide) f₂ l₂ low
  have p₃ := Path.ofBlock (n := 2) Llama2c.Main.lookup (by decide : "main" ∈ ["main","build_transformer"]) rfl
    (by change (Img.Fn.main.counts 14).length = 2; decide +kernel) (by decide) f₃ l₃ high
  have p₄ := Path.ofBlock (n := 8) Llama2c.Main.lookup (by decide : "main" ∈ ["main","build_transformer"]) rfl
    (by change (Img.Fn.main.counts 16).length = 8; decide +kernel) (by decide) f₄ l₄ enter
  have p₅ := Path.ofBlock (n := 9) Calls.Transformer.lookup (by decide : "build_transformer" ∈ ["main","build_transformer"]) rfl
    (by change (Img.Fn.build_transformer.counts 0).length = 9; decide +kernel) (by decide) f₅ l₅ call
  refine ⟨c,args,?_,(((p₁.trans p₂).trans p₃).trans p₄).trans p₅⟩
  change Musl.Fmt.MxDefault (c.args[39].get 32)
  rw [mx]
  exact slot.mx

end ProvableZdr.Llama2c.Composition.TransformerEnter
