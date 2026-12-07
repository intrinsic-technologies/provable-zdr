import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.SamplerLog
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.ReceiptPrefix

namespace ProvableZdr.Llama2c.Main.BuildTokenizerSampler
open X86Proofs X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM Spec Composition Concrete CallLegs Mallocng

private theorem interiorAppend {l row start now x after_ y}
    (whole : AllocatorInterior l Img.instrs row start samplerStack now x)
    (suffix : AllocatorInterior l Img.instrs now x samplerStack after_ y) :
    AllocatorInterior l Img.instrs row start samplerStack after_ y := by
  induction suffix with
  | entryState => exact whole
  | step _ before go ih => exact ih.step before go

theorem samplerInteriorPrefix {l row start stack now x e}
    (walk : AllocatorInterior l Img.instrs row start stack now x)
    (lower : row <+: e) (upper : e <+: now) :
    ∃ z, AllocatorInterior l Img.instrs row start stack e z := by
  induction walk with
  | entryState normal initial =>
    obtain rfl := lower.eq_of_length_le upper.length_le
    exact ⟨_,.entryState normal initial⟩
  | @step last a b d prev before go ih =>
    by_cases len : e.length≤last.length
    · exact ih (List.prefix_of_prefix_length_le upper (List.prefix_append last [d]) len)
    · have finished := upper.eq_of_length_le (by simp only [List.length_append,List.length_singleton]; omega)
      exact finished ▸ ⟨_,prev.step before go⟩

/-- A schedule at the entry PC opens a second receipt. D's bound for the
original invocation bounds the new one since they have the same stack
pointer and the entire suffix still lies within that original call. -/
theorem samplerLiveAgain {l row start now x} (opened : OpenHeapCall l (samplerKey now) now)
    (source : AllocatorInterior l Img.instrs row start samplerStack now x)
    (depth : AllocatorStackBound l Img.instrs row start samplerStack)
    (rsp : reg (atPrefix l now) .rsp=reg (atPrefix l row) .rsp)
    (room : (reg (atPrefix l row) .rsp).toNat+8<2^64) :
    HeapInvocation.Live l (samplerInvocation now x) now x := by
  refine ⟨.entryState source.physical.1 source.physical.2,opened,?_,rsp ▸ room⟩
  intro e z along
  change (reg (atPrefix l e) .rsp).toNat ≤ (reg (atPrefix l now) .rsp).toNat
  rw [rsp]
  exact depth (interiorAppend source along)

/-- The native stack bound excludes a completed call before the actual RET,
even for multiple decision prefixes at the same public entry PC. -/
theorem samplerGapInside {l row p start stack x}
    (closed : heapCallsClosed l row)
    (walk : AllocatorInterior l Img.instrs row start stack (row++p) x)
    (depth : AllocatorStackBound l Img.instrs row start stack)
    (room : (reg (atPrefix l row) .rsp).toNat+8<2^64)
    (aliases : ∀ e, row <+: e → e <+: row++p → publicAt l e →
      reg (atPrefix l e) .rsp=reg (atPrefix l row) .rsp) : NoReturn l row p := by
  apply noReturnOfMain closed
  intro e stop sub estop last _ pub pop
  have eStack := aliases e sub (estop.trans last) pub
  obtain ⟨_,inside⟩ := samplerInteriorPrefix walk (sub.trans estop) last
  have bound := depth inside
  rw [pop,eStack,BitVec.toNat_add] at bound
  change ((reg (atPrefix l row) .rsp).toNat+8)%2^64 ≤ (reg (atPrefix l row) .rsp).toNat at bound
  rw [Nat.mod_eq_of_lt room] at bound
  omega

private theorem heapAfterTimers {m k E J} (times : TimersExpired m k) (h : HeapInv E m J) : HeapInv E k J := by
  induction times with
  | refl => exact h
  | expire tm _ _ _ _ ih => exact ih h.expired

/-- Repeated observations of the malloc entry carry a heap and census even
while earlier invocations at that PC are still open. -/
theorem samplerSiteAgain {l row p H} (cut : CutState l .sampler row H)
    (entry : At l .sampler (atPrefix l (row++p))) (gap : NoReturn l row p)
    (times : TimersExpired (atPrefix l row).external (atPrefix l (row++p)).external)
    (limit : DataLimitAt (atPrefix l (row++p)).external) : SiteFacts l (row++p) := by
  have held := heapAfterTimers times cut.heap.inv
  apply samplerHeapSiteFacts entry (heapOnMain cut.heap gap held) _ (firstHeap_dataBase_le l) limit
  intro J recorded
  obtain ⟨fixed,k,history⟩ := recorded.history
  exact cut.extra.2 J fixed k (receiptsBeforeGap history gap)

end ProvableZdr.Llama2c.Main.BuildTokenizerSampler
