import ProvableZdr.Llama2c.MapWeights.TaggedRow
import ProvableZdr.Llama2c.MapWeights.TerminalBack

namespace ProvableZdr.Llama2c.MapWeights
open LinuxUser Spec Composition Concrete CallLegs

/-- The closed weights row: the mapper's native call and its site interval,
    with the reader's terminal callback at every weights cut. -/
theorem weightsRowClosed (l : Launch) :
    NativeCallAt carry l .weights ∧ SiteInterval l .weights (some .weightsBack) :=
  weightsRow (fun _ _ cut at_ => terminalBackAtWeights cut at_)

/-- Exact type of the part `Parts.weights`. -/
theorem weightsField : ∀ l, HeapRoom Concrete.accounts l → NativeCallAt Concrete.carry l .weights :=
  fun l _ => (weightsRowClosed l).1

/-- The weights site interval, from the same physical walk. -/
theorem weightsSites : ∀ l, SiteInterval l .weights (some .weightsBack) :=
  fun l => (weightsRowClosed l).2

end ProvableZdr.Llama2c.MapWeights
