import ProvableZdr.Llama2c.Game.Carry
import ProvableZdr.Llama2c.Launch.Foreign.Segments
import ProvableZdr.Llama2c.MapWeights.Contract

namespace ProvableZdr.Llama2c.MapWeights

open LinuxUser Mallocng Composition Composition.Concrete

/-- The reader has charged its FILE before entering the mapper. The frozen
    data limit covers that charge and the ten remaining weight requests. -/
theorem roomAtCut {l ds H} (cut : CutState l .weights ds H) :
    SiteRoom (atPrefix l ds).external H := by
  apply SiteRoom.of_entry
  intro proc lim current selected
  have soft := cut.kernel.dataLimit.soft current selected
  change 5368709120 ≤ lim.soft.toNat at soft
  have paid : Budget.Ordinary (firstHeap l) H [1264] 0 := cut.budget
  have pages := paid.allowance
  change H.dataPages ≤ 0 + (Budget.need 1264 + 0) + 24 * 0 at pages
  have reserve : 3 + Budget.need 1264 + (Allocation.all.map (fun a => Budget.need a.bytes)).sum
      ≤ 5368709120 / 4096 := by decide +kernel
  have image : (firstHeap l).dataBase ≤ 3 := Launch.Foreign.dataPagesAtLaunch l.ok.loaded
  have base : H.dataBase ≤ 3 := cut.heap.base ▸ image
  change H.dataBase + H.dataPages + _ ≤ lim.soft.toNat / 4096
  omega

/-- The saved physical reader frame identifies all three mapper pointer arguments. -/
theorem argumentsAtCut {l ds H} (cut : CutState l .weights ds H) :
    let s := atPrefix l ds
    let t := reg s .rsp + 200
    reg s .rdi = t + 32 ∧ reg s .rsi = t ∧
      reg s .rdx = X86Proofs.memLoad s.external (t+272) 64 + 256 := by
  obtain ⟨entered,tail,_,_,inner,stack,_⟩ := cut.saved
  obtain ⟨_,_,_,args⟩ := inner
  obtain ⟨dst,config,map⟩ := args rfl
  change reg (atPrefix l ds) .rsp + 120 = _ at stack
  rw [←stack] at dst config map
  have addr : reg (atPrefix l ds) .rsp + 120 + 80 = reg (atPrefix l ds) .rsp + 200 := by bv_omega
  rw [addr] at dst config map
  exact ⟨dst,config,map⟩

/-- Main's full stack window covers both bytes even though the mapper itself
    only needs a smaller writable window for its instructions. -/
theorem sentinelLayoutAtCut {l ds H} (cut : CutState l .weights ds H) {p : Plan}
    (env : p.env = heapEnv l) (sp : p.outer.rsp = reg (atPrefix l ds) .rsp)
    (obj : word p.outer.args 7 = reg (atPrefix l ds) .rsp + 232) :
    SentinelLayout p (reg (atPrefix l ds) .rsp + 120) := by
  let B := reg (atPrefix l ds) .rsp + 120
  have slot : WeightsSlot l ds H (atPrefix l ds) := cut.extra.2.2
  have win := slot.heap.window
  have stackLow := slot.layout.stackBase
  have stackHigh := win.high
  change 0x419000 ≤ (B+968).toNat - 32712 at stackLow
  change (B+968).toNat + 56 ≤ LinuxUserProofs.Memory.userLimit at stackHigh
  have add : (B+968).toNat = B.toNat + 968 := by bv_omega
  have low : 0x419000 + 1729 ≤ B.toNat := by omega
  have high : B.toNat < LinuxUserProofs.Memory.userLimit := by omega
  refine ⟨?_,low,high,?_,?_⟩
  · rw [sp]; bv_omega
  · intro j hj
    have which : j = 1729 ∨ j = 1217 := by simpa using hj
    obtain ⟨r,hr,lo,hi⟩ := slot.layout.stackForeign
    rw [env]
    change ∃ k ∈ (heapEnv l).foreign, k.1.toNat ≤ (B - BitVec.ofNat 64 j).toNat ∧ (B - BitVec.ofNat 64 j).toNat + 1 ≤ k.1.toNat + k.2
    refine ⟨r,hr,?_,?_⟩
    all_goals
      change r.1.toNat ≤ ((B+968)-32712).toNat at lo
      change ((B+968)-32712).toNat + (32712+56) ≤ r.1.toNat + r.2 at hi
      have start : ((B+968)-32712).toNat = (B+968).toNat - 32712 := win.base
      have sel := rsp_sub_toNat (a := B) (k := j) (by omega)
      omega
  · intro j hj
    have which : j = 1729 ∨ j = 1217 := by simpa using hj
    left
    change (B - BitVec.ofNat 64 j).toNat + 1 ≤ (word p.outer.args 7).toNat
    rw [obj]
    change _ ≤ (reg (atPrefix l ds) .rsp + 232).toNat
    have same : reg (atPrefix l ds) .rsp + 232 = B + 112 := by dsimp [B]; bv_omega
    rw [same,rsp_sub_toNat (a := B) (k := j) (by omega)]
    unfold LinuxUserProofs.Memory.userLimit at high
    bv_omega

end ProvableZdr.Llama2c.MapWeights
