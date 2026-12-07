import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.SiteFacts
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.SamplerCut
import ProvableZdr.Llama2c.Main.StartupLegs.Launch

namespace ProvableZdr.Llama2c.Main.BuildTokenizerSampler
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Spec Composition Concrete Mallocng

/-- The entire physical census at the actual entry is independent of the
global heap-room field. The launch bounds the image, B4 bounds every receipt
history, and the process selected at the cut supplies the five-GiB limit. -/
theorem samplerEntryFacts {l ds} (start : SiteBoundary l .sampler ds) : SiteFacts l ds :=
  samplerSiteFacts start (ReceiptPagesAt.sampler start.2.choose_spec.extra.2) (firstHeap_dataBase_le l)

theorem samplerPreFromSite {l ds H} (facts : SiteFacts l ds)
    (cut : CutState l .sampler ds H) (entry : At l .sampler (atPrefix l ds)) :
    let hc := heapCallAt l H (atPrefix l ds)
    (mallocSpec (HeapReply (some l.tid))).pre hc hc.call.args (atPrefix l ds).external := by
  have result := facts.heap 0x40639d entry.1 (Or.inl rfl)
  have bytes : (reg (atPrefix l ds) .rdi).toNat=256000 :=
    (congrArg BitVec.toNat (show reg (atPrefix l ds) .rdi=256000 from entry.2.1.2)).trans (by decide)
  dsimp only at result
  rw [ite_eq_right (by decide : (0x40639d : BitVec 64)≠0x406040),bytes] at result
  have pages := ((result (by decide)).2 H cut.heap).2
  apply samplerNativePreOfRoom entry cut.extra.1.1.toMainLocals
  rw [show Budget.need 256000=needPages 256000 by decide +kernel]
  exact pages

end ProvableZdr.Llama2c.Main.BuildTokenizerSampler
