import ProvableZdr.Gate.Census.Prov.Table

namespace ProvableZdr.Gate.Proof.Census.Prov
open Spec Spec.Gate LinuxUser LinuxUser.Machine

private theorem fixedObject_at (obj : FixedObject) (h : List Edge) :
    obj.objectBound.start.At h obj.bounds.1 := by
  cases obj <;> exact ⟨_, rfl, rfl⟩

/-- These assertions follow from the checked store widths and object limits
independently of the incoming registers, including at a control-flow join. -/
theorem fixedCase_holds (pc : Nat) (h : List Edge) (s : KernelState) (ctx : ThreadContext) :
    (fixedCase pc).Holds h s ctx := by
  cases row : fixedRows.find? (fun p => p.1 == pc) with
  | none => simp [fixedCase, row, Case.Holds]
  | some p =>
    obtain ⟨ip, a, width⟩ := p
    cases objAt : fixedObjects.find? (fun o => o.fits a width) with
    | none => simp [fixedCase, row, objAt, Case.Holds]
    | some obj =>
      have fits : obj.fits a width = true := List.find?_some (p := fun o : FixedObject => o.fits a width) objAt
      obtain ⟨lo, hi, pos, bounded⟩ := of_decide_eq_true fits
      have end_ : obj.bounds.1 + obj.objectBound.capacity = obj.bounds.2 := by
        change obj.bounds.1 + (obj.bounds.2 - obj.bounds.1) = obj.bounds.2
        omega
      simp [fixedCase, row, objAt, Case.Holds]
      refine ⟨obj.bounds.1, fixedObject_at obj h, end_ ▸ bounded, ?_⟩
      intro b write
      obtain ⟨j, count, rfl⟩ := write
      have real : (BitVec.ofNat 64 a + BitVec.ofNat 64 j).toNat = a+j := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (show a < 2^64 by omega), Nat.mod_eq_of_lt (show j < 2^64 by omega),
          Nat.mod_eq_of_lt (by omega)]
      rw [real, end_]
      omega

/-- Any actual successor with neither a wrapper row nor a draw requirement
satisfies its table case. The fixed-store assertions hold at every such join. -/
theorem fixedLanding {h s ctx} (reached : ReleasePC.reached ctx.RIP.toNat = true)
    (ordinary : wrapperState ctx.RIP.toNat = none) (other : ctx.RIP.toNat ∉ sessionBlock)
    (prelude : ctx.RIP.toNat ∉ drawPrelude)
    (retry : ctx.RIP.toNat ∉ retryBody) (ingress : ctx.RIP.toNat ∉ sessionIngress)
    (spill : ctx.RIP.toNat ∉ spillLive) (sealR15 : ctx.RIP.toNat ∉ sealR15Sites)
    (sealSpill : ctx.RIP.toNat ∉ sealSpillSites)
    (draw : ctx.RIP.toNat ≠ 0x401450 ∧ ctx.RIP.toNat ≠ 0x401458) :
    HoldsAt operandTable h s ctx := by
  refine ⟨casesAt ctx.RIP.toNat, by simp [operandTable, reached], fixedCase ctx.RIP.toNat, ?_,
    fixedCase_holds _ _ _ _⟩
  simp [casesAt, draw.1, draw.2, ordinary, other, prelude, retry, ingress, spill, sealR15, sealSpill]

/-- Wrapper entry rows with no literal requirements accept any input register
file. Child-only rows are excluded even when they have no literal requirements. -/
private def operandNeedsSource (pc : Nat) : Bool :=
  if pc = 0x401450 ∨ pc = 0x401458 then true else
  match wrapperState pc with
  | none => decide (pc ∈ sessionBlock ∨ pc ∈ drawPrelude ∨ pc ∈ retryBody ∨ pc ∈ sessionIngress ∨
      pc ∈ spillLive ∨ pc ∈ sealR15Sites ∨ pc ∈ sealSpillSites)
  | some w => decide (w.issue ∈ childIssues) || !(constantFacts w.registers).isEmpty

def needsSource (pc : Nat) : Bool := (pointerStoreAt pc).isSome || operandNeedsSource pc

theorem landing {h s ctx} (reached : ReleasePC.reached ctx.RIP.toNat = true)
    (input : needsSource ctx.RIP.toNat = false) : HoldsAt gateTable h s ctx := by
  obtain ⟨empty,free⟩ := Bool.or_eq_false_iff.mp input
  apply table_of_operands (Option.isNone_iff_eq_none.mp (Option.isSome_eq_false_iff.mp empty))
  by_cases draw : ctx.RIP.toNat = 0x401450 ∨ ctx.RIP.toNat = 0x401458
  · simp [operandNeedsSource, draw] at free
  have neither := not_or.mp draw
  cases row : wrapperState ctx.RIP.toNat with
  | none =>
    have skip : ¬ (ctx.RIP.toNat ∈ sessionBlock ∨ ctx.RIP.toNat ∈ drawPrelude ∨
        ctx.RIP.toNat ∈ retryBody ∨ ctx.RIP.toNat ∈ sessionIngress ∨ ctx.RIP.toNat ∈ spillLive ∨
        ctx.RIP.toNat ∈ sealR15Sites ∨ ctx.RIP.toNat ∈ sealSpillSites) := by
      simpa only [operandNeedsSource,draw,ite_false,row,decide_eq_false_iff_not] using free
    obtain ⟨session, rest⟩ := not_or.mp skip
    obtain ⟨prelude, regions⟩ := not_or.mp rest
    obtain ⟨retry, rest⟩ := not_or.mp regions
    obtain ⟨ingress, rest⟩ := not_or.mp rest
    obtain ⟨spill, rest⟩ := not_or.mp rest
    obtain ⟨sealR15, sealSpill⟩ := not_or.mp rest
    exact fixedLanding reached row session prelude retry ingress spill sealR15 sealSpill neither
  | some w =>
    simp only [operandNeedsSource, draw, ite_false, row, Bool.or_eq_false_iff, decide_eq_false_iff_not,
      Bool.not_eq_false', List.isEmpty_iff] at free
    obtain ⟨parent, empty⟩ := free
    refine ⟨casesAt ctx.RIP.toNat, by simp [operandTable, reached], {}, ?_, by simp [Case.Holds]⟩
    simp [casesAt, draw, row, wrapperCases, parent, empty]

end ProvableZdr.Gate.Proof.Census.Prov
