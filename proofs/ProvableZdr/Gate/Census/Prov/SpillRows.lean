import ProvableZdr.Gate.Census.Prov.RegionTable

namespace ProvableZdr.Gate.Proof.Census.Prov
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUserProofs.Bridge CallSetup WriteCensus X86 X86.UserProcess X86Proofs
set_option maxRecDepth 8192

abbrev sessionSpillAddress := Control.phaseSP + 0x5e0

private theorem spillRows {pc} (live : pc ∈ spillLive) :
    casesAt pc = [regionCase pc ([sessionWord] ++ sealValues pc)] := by
  have checked : ∀ n ∈ spillLive, n ≠ 0x401450 ∧ n ≠ 0x401458 ∧ (wrapperState n).isNone ∧
      n ∉ sessionBlock ∧ n ∉ drawPrelude ∧ n ∉ retryBody ∧ n ∉ sessionIngress := by decide +kernel
  obtain ⟨a,b,w,c,d,e,f⟩ := checked _ live
  have disjoint : ∀ n ∈ spillLive, n ∉ sealR15Sites := by decide +kernel
  by_cases hasSeal : pc ∈ sealSpillSites
  · simp [casesAt, a,b,Option.isNone_iff_eq_none.mp w,c,d,e,f,live,hasSeal]
  · have noSeal := disjoint pc live
    simp [casesAt, a,b,Option.isNone_iff_eq_none.mp w,c,d,e,f,live,hasSeal,noSeal]

private theorem sessionWord_iff {h s ctx} : sessionWord.Holds h s ctx ↔ WordAt s sessionSpillAddress 0x44e040 := by
  simp [sessionWord, exactWord, ValueFact.Holds, Location.HasValue, Slot.At, Base.Denotes,
    Range.Contains, Origin.Denotes, sessionSpillAddress, Control.phaseSP]
  constructor
  · rintro ⟨v,⟨a,pos,w⟩,lo,hi⟩
    exact (show a = 0x447fb0 by omega) ▸ (show v = 0x44e040 by omega) ▸ w
  · intro word
    exact ⟨_,⟨_,rfl,word⟩,Nat.le_refl _,Nat.le_refl _⟩

theorem sealWord_iff {h s ctx} : sealWord.Holds h s ctx ↔ WordAt s (Control.phaseSP + 0x1c8) 0x5510f1 := by
  simp [sealWord, exactWord, ValueFact.Holds, Location.HasValue, Slot.At, Base.Denotes,
    Range.Contains, Origin.Denotes, Control.phaseSP]
  constructor
  · rintro ⟨v,⟨a,pos,w⟩,lo,hi⟩
    exact (show a = 0x447b98 by omega) ▸ (show v = 0x5510f1 by omega) ▸ w
  · intro word
    exact ⟨_,⟨_,rfl,word⟩,Nat.le_refl _,Nat.le_refl _⟩

private def sealR15Row (pc : Nat) : Case :=
  if pc ∈ sessionBlock then sessionCaseAt pc else regionCase pc (sessionValues pc)

private theorem sealR15Entries {pc} (member : pc ∈ sealR15Sites) :
    casesAt pc = [sealR15Row pc] := by
  have checked : ∀ n ∈ sealR15Sites, n ≠ 0x401450 ∧ n ≠ 0x401458 ∧
      (wrapperState n).isNone ∧ n ∉ drawPrelude ∧ n ∉ retryBody ∧ n ∉ spillLive := by decide +kernel
  have spillRelation : ∀ n ∈ sealR15Sites, n ∉ sealSpillSites ∨ n ∈ sessionIngress := by decide +kernel
  obtain ⟨a,b,ordinary,early,retry,spill⟩ := checked _ member
  by_cases block : pc ∈ sessionBlock
  · simp [casesAt, sealR15Row, a, b, Option.isNone_iff_eq_none.mp ordinary, early, retry, spill,
      member, block]
  · by_cases ingress : pc ∈ sessionIngress
    · simp [casesAt, sealR15Row, a, b, Option.isNone_iff_eq_none.mp ordinary, early, retry, spill,
        member, block, ingress]
    · have noSpill : pc ∉ sealSpillSites := (spillRelation pc member).resolve_right ingress
      simp [casesAt, sealR15Row, a, b, Option.isNone_iff_eq_none.mp ordinary, early, retry, spill,
        member, block, ingress, noSpill]

private def sealWordRow (pc : Nat) : Case :=
  if pc ∈ sessionIngress then regionCase pc (sessionValues pc)
  else regionCase pc ([sessionWord] ++ sealValues pc)

private theorem sealWordEntries {pc} (member : pc ∈ sealSpillSites) :
    casesAt pc = [sealWordRow pc] := by
  have checked : ∀ n ∈ sealSpillSites, n ≠ 0x401450 ∧ n ≠ 0x401458 ∧
      (wrapperState n).isNone ∧ n ∉ drawPrelude ∧ n ∉ retryBody ∧ n ∉ sessionBlock := by decide +kernel
  obtain ⟨a,b,ordinary,early,retry,session⟩ := checked _ member
  by_cases ingress : pc ∈ sessionIngress
  · simp [casesAt, sealWordRow, a, b, Option.isNone_iff_eq_none.mp ordinary, early, retry, session,
      member, ingress]
  · have coveredAll : ∀ n ∈ sealSpillSites, n ∈ sessionIngress ∨ n ∈ spillLive := by decide +kernel
    have spill : pc ∈ spillLive := (coveredAll pc member).resolve_left ingress
    simp [casesAt, sealWordRow, a, b, Option.isNone_iff_eq_none.mp ordinary, early, retry, session,
      member, ingress, spill]

theorem sealR15_of_table {h s ctx} (member : ctx.RIP.toNat ∈ sealR15Sites)
    (facts : HoldsAt gateTable h s ctx) : ctx.get .r15 = 0x5510f1 := by
  obtain ⟨c,hit,holds⟩ := cases_of_table facts
  rw [sealR15Entries member] at hit
  obtain rfl := List.mem_singleton.mp hit
  unfold sealR15Row at holds
  split at holds
  · have listed : sealR15 ∈ (sessionCaseAt ctx.RIP.toNat).values := by
      simp [sessionCaseAt, sealValues, member]
    exact BitVec.toNat_inj.mp (exactValue_iff.mp (holds.1 _ listed))
  · have listed : sealR15 ∈ sessionValues ctx.RIP.toNat := by
      simp [sessionValues, sealValues, member]
    exact BitVec.toNat_inj.mp (exactValue_iff.mp (holds.1 _ listed))

theorem sealWord_of_table {h s ctx} (member : ctx.RIP.toNat ∈ sealSpillSites)
    (facts : HoldsAt gateTable h s ctx) : WordAt s (Control.phaseSP + 0x1c8) 0x5510f1 := by
  obtain ⟨c,hit,holds⟩ := cases_of_table facts
  rw [sealWordEntries member] at hit
  obtain rfl := List.mem_singleton.mp hit
  unfold sealWordRow at holds
  split at holds
  · have listed : sealWord ∈ sessionValues ctx.RIP.toNat := by
      simp [sessionValues, sealValues, member]
    exact sealWord_iff.mp (holds.1 _ listed)
  · have listed : sealWord ∈ [sessionWord] ++ sealValues ctx.RIP.toNat := by
      simp [sealValues, member]
    exact sealWord_iff.mp (holds.1 _ listed)

theorem sessionWord_of_table {h s ctx} (live : ctx.RIP.toNat ∈ spillLive) (facts : HoldsAt gateTable h s ctx) :
    WordAt s sessionSpillAddress 0x44e040 := by
  obtain ⟨c,hit,holds⟩ := cases_of_table facts
  rw [spillRows live] at hit
  obtain rfl := List.mem_singleton.mp hit
  exact sessionWord_iff.mp (holds.1 _ List.mem_cons_self)

theorem spillLanding {h s ctx} (reached : ReleasePC.reached ctx.RIP.toNat = true)
    (live : ctx.RIP.toNat ∈ spillLive) (word : WordAt s sessionSpillAddress 0x44e040)
    (extra : ∀ f ∈ sealValues ctx.RIP.toNat, f.Holds h s ctx := by simp [sealValues]) :
    HoldsAt gateTable h s ctx := by
  have quiet : ∀ p ∈ spillLive, (pointerStoreAt p).isNone := by decide +kernel
  apply table_of_operands (Option.isNone_iff_eq_none.mp (quiet _ live))
  refine ⟨casesAt ctx.RIP.toNat, by simp [operandTable,reached], regionCase ctx.RIP.toNat ([sessionWord] ++ sealValues ctx.RIP.toNat),
    by simp [spillRows live], ?_, (fixedCase_holds _ _ _ _).2⟩
  intro f mem
  rcases List.mem_cons.mp mem with first | rest
  · obtain rfl := first
    exact sessionWord_iff.mpr word
  · exact extra f rest

private def writeRows := W4011a0P10.entries ++ W4011a0P17.entries ++ W4011a0P18.entries ++ W4011a0P19.entries

private theorem certified : WriteRegion writeRows := by
  intro row hit
  simp only [writeRows,List.mem_append] at hit
  rcases hit with ((a | b) | c) | d
  · exact W4011a0P10.write_region row a
  · exact W4011a0P17.write_region row b
  · exact W4011a0P18.write_region row c
  · exact W4011a0P19.write_region row d

private def knownWrite : WriteKind → Bool
  | .none | .call _ => true
  | .const a w => a.toNat == 0x447a98 && w == 8
  | _ => false

private def framed := (writeRows.filter (fun row => knownWrite row.2)).map (fun row => row.1.toNat)

private theorem covers : ∀ n ∈ spillLive, n ∈ framed := by decide +kernel

private theorem disjoint {a j k : Nat} (base : a = 0x447a98 ∨ a = 0x4479c8) (x : j < 8) (y : k < 8) :
    sessionSpillAddress + k ≠ (BitVec.ofNat 64 a + BitVec.ofNat 64 j).toNat := by
  change 0x447fb0 + k ≠ _
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show a < 2^64 by omega), Nat.mod_eq_of_lt (show j < 2^64 by omega),
    Nat.mod_eq_of_lt (by omega)]
  omega

/-- The write census reduces this entire interval to four stores at phaseSP+0xc8
and two CALL pushes at phaseSP-8. All other instructions have an empty footprint. -/
theorem sessionSpill_kept {h s w i u es} (inv : Invariant installed h s w) (on : Control.selected s)
    (live : s.RIP.toNat ∈ spillLive) (run : Engine.step P s (.run i) = .next u es)
    {v} (word : WordAt s sessionSpillAddress v) : WordAt u sessionSpillAddress v := by
  obtain ⟨⟨pc,wk⟩,row,atPC⟩ := List.mem_map.mp (covers _ live)
  obtain ⟨member,known⟩ := List.mem_filter.mp row
  have preserve := (certified (pc,wk) member inv on (BitVec.toNat_inj.mp atPC.symm) run).1
  have phase : ∀ n ∈ spillLive, (0x4011b1 ≤ n ∧ n ≤ 0x4057e4) ∨ (0x4057f6 ≤ n ∧ n < 0x405e1f) := by decide
  have stack : s.regValue .rsp = 0x4479d0 := BitVec.toNat_inj.mp
    (inv.endpoint.refined.machine.dispatcher.stack _ (Control.activeContext on.1 on.2) (phase _ live))
  refine ⟨word.1,word.2.1,fun k small => (preserve _ ?_).trans (word.2.2 k small)⟩
  change knownWrite wk = true at known
  cases wk <;> simp only [knownWrite,Bool.and_eq_true,beq_iff_eq] at known <;> try contradiction
  case none => exact fun bad => bad.elim
  case const addr width =>
    obtain ⟨literal,rfl⟩ := known
    obtain rfl : addr = BitVec.ofNat 64 0x447a98 := BitVec.toNat_inj.mp literal
    rintro ⟨j,lt,eq⟩
    exact disjoint (.inl rfl) lt small eq
  case call len =>
    rintro ⟨j,lt,eq⟩
    have slot : pushAddr s = 0x4479c8 := by change s.regValue .rsp - 8 = _; rw [stack]; rfl
    rw [slot] at eq
    exact disjoint (.inr rfl) lt small eq

end ProvableZdr.Gate.Proof.Census.Prov
