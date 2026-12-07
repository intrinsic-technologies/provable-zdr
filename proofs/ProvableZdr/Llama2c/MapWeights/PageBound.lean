import ProvableZdr.Llama2c.MapWeights.ReceiptBound
import ProvableZdr.Llama2c.MapWeights.Layout
import ProvableZdr.Llama2c.Launch.StateSlot

namespace ProvableZdr.Llama2c.MapWeights
open LinuxUser Composition Concrete Mallocng

/-- The native site's enumeration and the composition's schedule charge the same
    ten requests in order, including the seven equal descriptor sizes. -/
theorem allocationBytes_eq_weights : Allocation.all.map Allocation.bytes = Concrete.weights := by decide

theorem mapperBackAllowance {l ds finish H} (slot : WeightsSlot l ds H (atPrefix l ds))
    (calls : MapperPops l ds finish (Allocation.all.map Allocation.bytes)) :
    CheckpointPageBound l finish :=
  mapperReceiptBound (allocationBytes_eq_weights ▸ calls) slot.receiptBound

end ProvableZdr.Llama2c.MapWeights
