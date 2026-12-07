import ProvableZdr.Llama2c.Main.StartupLegs.Facts

/-! # The composition's `launch` field -/

namespace ProvableZdr.Llama2c.Composition

/-- The shared cut invariant and its evidence at every allowed launch. -/
structure LaunchResources : Prop where
  facts : ∀ l, Concrete.LaunchFacts l

/-- `Parts.launch`: the launch facts at every allowed launch. -/
theorem launchResources : LaunchResources := ⟨Concrete.launchFacts⟩

end ProvableZdr.Llama2c.Composition
