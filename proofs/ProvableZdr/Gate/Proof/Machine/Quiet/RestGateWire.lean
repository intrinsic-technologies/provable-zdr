import ProvableZdr.Gate.Proof.Machine.Quiet.RestForkWire
import ProvableZdr.Gate.Proof.Sub.Kept.Edge
import ProvableZdr.Gate.Proof.Sub.Kept.OfSrc
import ProvableZdr.Gate.Proof.Sub.ReadParts.WireReadBytes
import ProvableZdr.Gate.Contracts.Wire.AttestPublicBytes

namespace ProvableZdr.Gate.Proof.QuietRest
open Spec Spec.Gate LinuxUser LinuxUserProofs Sub.Kept

private def scalarRow : Row where
  anchors := []
  live := []
  bytes := [(0x451040, 0x451060)]

/-- Source addresses where the instruction's write bounds can overlap the attestation scalar. -/
def scalarStorePCs : List (BitVec 64) :=
  (WriteCensus.All.allEntries.filter fun p => !writeOK scalarRow p.1.toNat p.2).map Prod.fst

/-- The monitor still requires a saved NSM attestation at this site. -/
def retainsScalar (h : List Edge) (s : KernelState) : Prop :=
  siteAt h s ∈ Successor.keySites ∧ ∃ key,
    (monAt installed h).session.phase = .load key ∨
      ∃ f, (monAt installed h).session.phase = .sending f (.load key)

/-- Outside the wire rows, its only live data can be the saved attestation.
If the monitor has no use for it, the successor memory may change freely. -/
theorem wire_inactive {h s w} (sel : Control.selected s)
    (outside : outsideWire s.RIP.toNat) (inactive : ¬retainsScalar h s) :
    WireRefinement installed h s w := by
  simp only [outsideWire, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
    decide_eq_false_iff_not, Bool.and_eq_false_imp, decide_eq_true_eq] at outside
  obtain ⟨⟨off, record⟩, _⟩ := outside
  simp only [Successor.wirePCs, List.mem_append, not_or] at off
  obtain ⟨⟨⟨⟨⟨loops, frames⟩, read⟩, write⟩, returnedRead⟩, returnedWrite⟩ := off
  constructor
  · intro header _ pc
    cases header <;> simp_all
  · intro d u es c edge _ called parent
    exact (Successor.user_no_call sel called parent).elim
  · exact fun _ pc => (frames pc).elim
  · intro d u es c edge _ called parent
    exact (Successor.user_no_call sel called parent).elim
  · exact fun _ _ pc => (read pc).elim
  · exact fun _ _ pc => (write pc).elim
  · exact fun _ _ pc => (returnedRead pc).elim
  · exact fun _ _ pc => (returnedWrite pc).elim
  · exact fun _ lo hi => (record lo hi).elim
  · exact fun key site phase => (inactive ⟨site, key, phase⟩).elim

/-- An ordinary gate instruction away from the protocol cuts keeps the wire whenever the
write census protects the retained scalar. A register-only step keeps it directly. -/
theorem wire_gate_away {h s w i u es} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (hist : h ≠ []) (gate : Control.GateInstruction s) (sel : Control.selected s)
    (step : Engine.step P s (.run i) = .next u es) (quiet : NoEmission h s (.run i) u es)
    (ordinary : s.RIP ∉ CallSetup.syscallPCs) (outside : outsideWire u.RIP.toNat)
    (safe : ¬retainsScalar (h ++ [⟨s,.run i,u,es⟩]) u ∨
      u.external = s.external ∨ s.RIP ∉ scalarStorePCs) :
    WireRefinement installed (h ++ [⟨s,.run i,u,es⟩]) u w := by
  rcases Census.pid1_run_row_or_syscall inv sel step with row | ⟨_, _, _, _, issued⟩
  · have selected : Control.selected u := ⟨row.current.trans sel.1, row.task ▸ sel.2⟩
    rcases safe with inactive | safe
    · exact wire_inactive selected outside inactive
    apply wire_selected_away inv hist quiet selected outside
    rcases safe with ext | away
    · simp only [memory, ext]
    obtain ⟨b, size, old⟩ := scalar_bytes inv src
    have bytes (j : Nat) (small : j < b.size) :
        Control.gateByte u (0x451040+j) = Control.gateByte s (0x451040+j) := by
      apply own_bytes_of_ok (r := scalarRow) inv (parts_of_src src) (past_of_src src) sel
        (Census.gate_reached_of_gateInstruction gate) _ step
      · exact ⟨_, List.mem_singleton_self _, by omega, by omega⟩
      · intro wk mem
        cases ok : writeOK scalarRow s.RIP.toNat wk with
        | true => rfl
        | false => exact (away (List.mem_map.mpr ⟨(s.RIP, wk), List.mem_filter.mpr
            ⟨mem, by simp [ok]⟩, rfl⟩)).elim
    have pos : 0 < b.size := by omega
    have anchor : (Control.gateByte u (0x451040+0)).isSome := by
      rw [bytes 0 pos, Contracts.Wire.gateByte_of_bytesAt old ⟨0,pos⟩]
      rfl
    have next := ReadParts.bytesAt_keep old ⟨_, anchor⟩ bytes
    simpa only [bytesAt, size] using next.trans old.symm
  · exact (ordinary issued.site).elim

end ProvableZdr.Gate.Proof.QuietRest
