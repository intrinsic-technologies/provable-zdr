import ProvableZdr.Llama2c.Game.SiteIntervals

namespace ProvableZdr.Llama2c.Main.BuildTokenizerSampler
open LinuxUser LinuxUserProofs Spec Composition Concrete Mallocng

theorem beforeSamplerPages_eq : beforeSamplerPages = 1234145 := by decide +kernel

/-- R's schedule for a particular recorded heap implies the numerical bound.
Free calls in the final ordinary phase can change the heap representation. -/
theorem pagesOfSamplerBudget {l J} (budget : BudgetAt l .sampler J) :
    J.dataPages ≤ beforeSamplerPages := by
  obtain ⟨mid,last,prior,pieces,rest⟩ := budget
  have early := prior.allowance
  have packed := pieces.pages
  have late := rest.allowance
  have zero : (firstHeap l).dataPages = 0 := rfl
  simp only [zero,Nat.zero_add,Nat.mul_zero,Nat.add_zero,List.reverse_nil,List.map_nil,List.sum_nil]
    at early late
  unfold beforeSamplerPages
  omega

/-- The resource limit of the process selected by the current instruction. -/
def DataLimitAt (m : KernelData) : Prop :=
  ∀ proc lim, m.currentProcess? = some proc → proc.limits[RLIMIT_DATA]? = some lim →
    Llama2c.dataLimit ≤ lim.soft.toNat

theorem dataLimitAtCut {l c ds} (start : SiteBoundary l c ds) : DataLimitAt (atPrefix l ds).external := by
  obtain ⟨_,_,cut⟩ := start
  exact fun _ _ selected limit => cut.kernel.dataLimit.soft selected limit

/-- The sampler site uses the physical census from each recorded heap.
Its own full 256,000-byte request adds at most 65 pages of required room. -/
theorem samplerHeapSiteFacts {l ds H} (entry : At l .sampler (atPrefix l ds)) (heap : HeapAt l ds H)
    (historyB4 : SamplerHistoryBound l ds)
    (imageL : (firstHeap l).dataBase ≤ 3) (limit : DataLimitAt (atPrefix l ds).external) :
    SiteFacts l ds := by
  have pc : (Machine.ThreadContext.capture (atPrefix l ds)).RIP = 0x40639d := entry.1.rip
  have bytes : (reg (atPrefix l ds) .rdi).toNat = 256000 := by
    rw [show reg (atPrefix l ds) .rdi = 256000 from entry.2.1.2]
    decide
  constructor
  · intro addr atAddr _
    dsimp only
    intro _
    have isMalloc : addr=0x40639d := atAddr.rip.symm.trans pc
    subst addr
    refine ⟨⟨H,heap⟩,?_⟩
    intro J recorded
    refine ⟨recorded.inv.2.2.budget,?_⟩
    intro proc lim selected limits
    have pages := historyB4 J recorded
    rw [beforeSamplerPages_eq] at pages
    have base : J.dataBase ≤ 3 := recorded.base ▸ imageL
    have soft := limit proc lim selected limits
    change 5368709120 ≤ lim.soft.toNat at soft
    change J.dataBase + J.dataPages + needPages (if (0x40639d : BitVec 64)=0x406040 then _ else _) ≤
      lim.soft.toNat / 4096
    rw [ite_eq_right (by decide : (0x40639d : BitVec 64) ≠ 0x406040),bytes,
      show needPages 256000 = 65 by decide]
    omega
  · intro atExit
    exact absurd (pc.symm.trans atExit.rip) (by decide : (0x40639d : BitVec 64) ≠ 0x401040)

theorem samplerSiteFacts {l ds} (start : SiteBoundary l .sampler ds)
    (historyB4 : SamplerHistoryBound l ds)
    (imageL : (firstHeap l).dataBase ≤ 3) (limit : DataLimitAt (atPrefix l ds).external := dataLimitAtCut start) :
    SiteFacts l ds := by
  obtain ⟨here,H,cut⟩ := start
  exact samplerHeapSiteFacts here.1 cut.heap historyB4 imageL limit

/-- An instruction outside the three observed entry addresses discharges
both observations at its exact prefix. -/
theorem siteFactsOfOrdinary {l ds}
    (pc : ∀ p ∈ ([0x40639d,0x406040,0x401040] : List (BitVec 64)),
      (Machine.ThreadContext.capture (atPrefix l ds)).RIP ≠ p) : SiteFacts l ds := by
  constructor
  · rintro p at_ (rfl|rfl) _ <;> exact (pc _ (by decide) at_.rip).elim
  · intro at_; exact (pc _ (by decide) at_.rip).elim

end ProvableZdr.Llama2c.Main.BuildTokenizerSampler
