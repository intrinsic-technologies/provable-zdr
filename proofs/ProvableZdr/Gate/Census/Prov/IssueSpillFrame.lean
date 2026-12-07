import ProvableZdr.Gate.Census.Prov.IssueSpillSites
import ProvableZdr.Gate.Census.Prov.Regions
import ProvableZdr.Gate.Census.Prov.Check
import ProvableZdr.Gate.Census.Prov.WordMemory
import ProvableZdr.Gate.Proof.WriteCensus.All

namespace ProvableZdr.Gate.Proof.Census.Prov
open Spec Spec.Gate LinuxUser LinuxUser.Machine WriteCensus CallSetup X86 X86.UserProcess X86Proofs

/-- Intervals during which the output pointer or NSM response pointer must
survive in the phase frame. Ends of helper invocations use their saved CALL. -/
inductive IssueSpill where
  | output | response

def IssueSpill.sites : IssueSpill → List Nat
  | .output => sealSpillSites | .response => responseSpillSites

def IssueSpill.address : IssueSpill → Nat
  | .output => 0x447b98 | .response => 0x447a60

def IssueSpill.store : IssueSpill → Nat
  | .output => 0x4038a3 | .response => 0x402ed8

def IssueSpill.sourceReg : IssueSpill → X86.Syntax.Reg
  | .output => .r15 | .response => .rbx

/-- A returning CALL has two relevant addresses, its immediate target and
its eventual continuation. The rank check accounts for the diverging panic
call whose numerical continuation happens to be in the output region. -/
def phaseTargets : Flow → List Nat
  | .next ns => ns
  | .call target cont => if (retirementRank target).isSome then [target] else [target,cont]
  | .syscall cont => [cont]
  | .ret | .invalid => []

private def disjointWrite (slot : IssueSpill) : WriteKind → Bool
  | .none | .call _ => true
  | .const a w => decide (a.toNat + w ≤ 2^64 ∧ (a.toNat + w ≤ slot.address ∨ slot.address + 8 ≤ a.toNat))
  | _ => false

private def framedPCs (slot : IssueSpill) := WriteCensus.All.allEntries.filterMap fun (pc,kind) =>
  if disjointWrite slot kind then some pc.toNat else none

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3000000 in
private theorem responseFrames : ∀ p ∈ responseSpillSites, p ∈ framedPCs .response := by
  decide +kernel

private theorem outputSpillFrames : ∀ p ∈ spillLive ++ [0x403920], p ∈ framedPCs .output := by
  decide +kernel

private theorem spillSubset : ∀ p ∈ spillLive, p ∈ sealSpillSites := by
  decide +kernel

private theorem phasePCs (slot : IssueSpill) : ∀ n ∈ slot.store :: slot.sites,
    (0x4011b1 ≤ n ∧ n ≤ 0x4057e4) ∨ (0x4057f6 ≤ n ∧ n < 0x405e1f) := by
  cases slot <;> decide +kernel

/-- The sole initializing instruction writes the actual source register as a
64-bit word. In particular, the response store supersedes the earlier memcpy. -/
theorem IssueSpill.written (slot : IssueSpill) {h s i u es} (m : Control.MachineControl h s)
    (on : Control.selected s) (ip : s.RIP.toNat = slot.store) (step : Engine.step P s (.run i) = .next u es) :
    WordAt u slot.address (s.regValue slot.sourceReg).toNat := by
  cases slot with
  | output =>
    have pos : s.RIP = 0x4038a3 := BitVec.toNat_inj.mp ip
    have sp : s.regValue .rsp = 0x4479d0 := phaseRsp_eq m on pos (by decide)
    obtain ⟨eff,_,ext⟩ := F4011a0P10.row4038a3.step m on pos step
    have write : memLoad u.external (s.regValue .rsp + 0x1c8) 64 = s.regValue .r15 := eff.writes
    rw [sp] at write
    exact WordAt.of_bss_load (addr := 0x447b98) m on (by rw [ext]) (by decide) (by decide) write
  | response =>
    have pos : s.RIP = 0x402ed8 := BitVec.toNat_inj.mp ip
    have sp : s.regValue .rsp = 0x4479d0 := phaseRsp_eq m on pos (by decide)
    obtain ⟨eff,_,ext⟩ := F4011a0P07.row402ed8.step m on pos step
    have write : memLoad u.external (s.regValue .rsp + 0x90) 64 = s.regValue .rbx := eff.writes
    rw [sp] at write
    exact WordAt.of_bss_load (addr := 0x447a60) m on (by rw [ext]) (by decide) (by decide) write

/-- Every measured phase-body instruction in either live interval preserves
the word, including the immediate stack push of each CALL. -/
theorem IssueSpill.response_kept {h s w i u es v} (inv : Invariant installed h s w)
    (on : Control.selected s) (live : s.RIP.toNat ∈ responseSpillSites) (word : WordAt s 0x447a60 v)
    (step : Engine.step P s (.run i) = .next u es) : WordAt u 0x447a60 v := by
  obtain ⟨⟨pc,kind⟩,mem,select⟩ := List.mem_filterMap.mp (responseFrames _ live)
  dsimp only at select
  split at select
  next ok =>
    have ip : s.RIP = pc := BitVec.toNat_inj.mp (Option.some.inj select).symm
    have frame := (WriteCensus.All.allEntries_spec (pc,kind) mem inv on ip step).1
    have livePC : pc.toNat ∈ responseSpillSites := by simpa [ip] using live
    have sp : s.regValue .rsp = 0x4479d0 := phaseRsp_eq inv.endpoint.refined.machine on ip
      ((phasePCs .response _ (List.mem_cons_of_mem _ (by simpa [IssueSpill.sites] using livePC))).imp id (fun h => ⟨h.1, by omega⟩))
    refine ⟨word.1,word.2.1,fun j small => (frame _ ?_).trans (word.2.2 j small)⟩
    cases kind <;> simp only [disjointWrite, IssueSpill.address, decide_eq_true_eq] at ok <;> try contradiction
    case none => exact fun bad => bad.elim
    case const a width =>
      rintro ⟨k,lt,eq⟩
      have bounds : a.toNat + width ≤ 2^64 := (of_decide_eq_true ok).1
      have sumlt : a.toNat + k < 2^64 := by omega
      have eq' : 0x447a60 + j = a.toNat + k := by
        simpa [BitVec.toNat_add, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (show k < 2^64 by omega), Nat.mod_eq_of_lt sumlt] using eq
      rcases (of_decide_eq_true ok).2 with low | high <;> omega
    case call len =>
      rintro ⟨k,lt,eq⟩
      have push : pushAddr s = 0x4479c8 := by change s.regValue .rsp - 8 = _; rw [sp]; rfl
      rw [push, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show k < 2^64 by omega)] at eq
      have above : 0x4479d0 ≤ 0x447a60 := by decide
      change 0x447a60 + j = (0x4479c8 + k) % 2^64 at eq
      omega
  next => contradiction

theorem IssueSpill.output_kept {h s w i u es v} (inv : Invariant installed h s w)
    (on : Control.selected s) (live : s.RIP.toNat ∈ spillLive ∨ s.RIP.toNat = 0x403920)
    (word : WordAt s 0x447b98 v) (step : Engine.step P s (.run i) = .next u es) :
    WordAt u 0x447b98 v := by
  obtain ⟨⟨pc,kind⟩,mem,select⟩ := List.mem_filterMap.mp (outputSpillFrames _ (live.elim
    (fun h => List.mem_append.mpr (Or.inl h))
    (fun h => List.mem_append.mpr (Or.inr (by simp [h])))))
  dsimp only at select
  split at select
  next ok =>
    have ip : s.RIP = pc := BitVec.toNat_inj.mp (Option.some.inj select).symm
    have frame := (WriteCensus.All.allEntries_spec (pc,kind) mem inv on ip step).1
    have phaseLive : pc.toNat ∈ sealSpillSites := by
      have source : pc.toNat ∈ spillLive ∨ pc.toNat = 0x403920 := by simpa [ip] using live
      exact source.elim (fun h => spillSubset _ h) (fun h => by rw [h]; decide)
    have sp : s.regValue .rsp = 0x4479d0 := phaseRsp_eq inv.endpoint.refined.machine on ip
      ((phasePCs .output _ (List.mem_cons_of_mem _ phaseLive)).imp id (fun h => ⟨h.1, by omega⟩))
    refine ⟨word.1,word.2.1,fun j small => (frame _ ?_).trans (word.2.2 j small)⟩
    cases kind <;> simp only [disjointWrite, IssueSpill.address, decide_eq_true_eq] at ok <;> try contradiction
    case none => exact fun bad => bad.elim
    case const a width =>
      rintro ⟨k,lt,eq⟩
      have bounds : a.toNat + width ≤ 2^64 := (of_decide_eq_true ok).1
      have sumlt : a.toNat + k < 2^64 := by omega
      have eq' : 0x447b98 + j = a.toNat + k := by
        simpa [BitVec.toNat_add, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (show k < 2^64 by omega), Nat.mod_eq_of_lt sumlt] using eq
      rcases (of_decide_eq_true ok).2 with low | high <;> omega
    case call len =>
      rintro ⟨k,lt,eq⟩
      have push : pushAddr s = 0x4479c8 := by change s.regValue .rsp - 8 = _; rw [sp]; rfl
      rw [push, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show k < 2^64 by omega)] at eq
      have above : 0x4479d0 ≤ 0x447b98 := by decide
      change 0x447b98 + j = (0x4479c8 + k) % 2^64 at eq
      omega
  next => contradiction

private def sealDisjointWrite : WriteKind → Bool
  | .none | .call _ => true
  | .const a w => decide (a.toNat + w ≤ 2^64 ∧
      (a.toNat + w ≤ 0x447b98 ∨ 0x447b98 + 8 ≤ a.toNat))
  | .regDisp r d w => decide (r.val = 3 ∧ w ≤ 8 ∧
      (d.toNat = 0x1030b4 ∨ d.toNat = 0x1030b5 ∨ d.toNat = 0x1030b6))
  | _ => false

private def sealFramedPCs := WriteCensus.All.allEntries.filterMap fun (pc, kind) =>
  if sealDisjointWrite kind then some pc.toNat else none

private theorem sealFrames : ∀ p ∈ sealSpillSites, p ≠ 0x4038a3 → p ≠ 0x403920 →
    p ∈ sealFramedPCs := by
  decide +kernel

theorem IssueSpill.output_kept_seal {h s w i u es v} (inv : Invariant installed h s w)
    (on : Control.selected s) (base : s.regValue .rbx = 0x44e040)
    (live : s.RIP.toNat ∈ sealSpillSites) (notStore : s.RIP.toNat ≠ 0x4038a3)
    (notMemcpy : s.RIP.toNat ≠ 0x403920) (word : WordAt s 0x447b98 v)
    (step : Engine.step P s (.run i) = .next u es) : WordAt u 0x447b98 v := by
  obtain ⟨⟨pc, kind⟩, mem, select⟩ := List.mem_filterMap.mp (sealFrames _ live notStore notMemcpy)
  dsimp only at select
  split at select
  next ok =>
    have ip : s.RIP = pc := BitVec.toNat_inj.mp (Option.some.inj select).symm
    have frame := (WriteCensus.All.allEntries_spec (pc, kind) mem inv on ip step).1
    have sp : s.regValue .rsp = 0x4479d0 := phaseRsp_eq inv.endpoint.refined.machine on ip
      ((phasePCs .output _ (List.mem_cons_of_mem _ (by simpa [IssueSpill.sites, ip] using live))).imp id (fun h => ⟨h.1, by omega⟩))
    refine ⟨word.1, word.2.1, fun j small => (frame _ ?_).trans (word.2.2 j small)⟩
    cases kind <;> simp only [sealDisjointWrite, IssueSpill.address,
      Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ok <;> try contradiction
    case none => exact fun bad => bad.elim
    case const a width =>
      rintro ⟨k, lt, eq⟩
      have bounds : a.toNat + width ≤ 2^64 := ok.1
      have sumlt : a.toNat + k < 2^64 := by omega
      have eq' : 0x447b98 + j = a.toNat + k := by
        simpa [BitVec.toNat_add, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (show k < 2^64 by omega), Nat.mod_eq_of_lt sumlt] using eq
      rcases ok.2 with low | high <;> omega
    case call len =>
      rintro ⟨k, lt, eq⟩
      have push : pushAddr s = 0x4479c8 := by change s.regValue .rsp - 8 = _; rw [sp]; rfl
      rw [push, BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (show k < 2^64 by omega)] at eq
      change 0x447b98 + j = (0x4479c8 + k) % 2^64 at eq
      omega
    case regDisp r d width =>
      have hr : r.val = 3 := ok.1
      have r3 : r = (3 : Fin 16) := Fin.ext hr
      have gpr : gpr64 s (3 : Fin 16) = s.regValue .rbx := by rfl
      intro bad
      simp only [WriteKind.MayWrite] at bad
      rcases bad with ⟨k, lt, eq⟩
      rw [r3, gpr, base] at eq
      have kw : width ≤ 8 := ok.2.1
      have dlt : d.toNat < 0x1030b7 := by rcases ok.2.2 with h | h | h <;> omega
      have dge : 0x1030b4 ≤ d.toNat := by rcases ok.2.2 with h | h | h <;> omega
      have cb : (4513856 : BitVec 64).toNat = 4513856 := rfl
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, cb] at eq
      omega
  next => contradiction

end ProvableZdr.Gate.Proof.Census.Prov
