import ProvableZdr.Llama2c.Main.Cleanup.DescriptorWalk
import ProvableZdr.Llama2c.CallLegs.Contract

namespace ProvableZdr.Llama2c.Main.Cleanup
open Spec Composition Composition.Concrete Composition.CallLegs

/-- The linked transformer destructor releases its weights, calls __munmap
    on the model mapping, closes fd 3 and frees the run state. -/
theorem transformerFree (l : Launch) : NativeCallAt carry l .freeTransformer :=
  (Transformer.rowWithDescriptor l (Transformer.Descriptor.body l)).1

/-- Site facts at every physical prefix through the same destructor return. -/
theorem transformerFreeSites (l : Launch) : SiteInterval l .freeTransformer (some .transformerFreed) :=
  (Transformer.rowWithDescriptor l (Transformer.Descriptor.body l)).2

end ProvableZdr.Llama2c.Main.Cleanup
