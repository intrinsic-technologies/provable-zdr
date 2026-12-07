import ProvableZdr.Gate.Proof.Pid1Prov.PointerTransfer
import ProvableZdr.Gate.Proof.Pid1Prov.OutputSpill
import ProvableZdr.Gate.Proof.Sub.Kept.SaveCallsSrc
import ProvableZdr.Gate.Proof.Sub.Kept.SlotLoops.ScrubSitesSrc
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.ScrubWipeSrc

namespace ProvableZdr.Gate.Proof.Pid1Prov
open Spec Spec.Gate LinuxUser LinuxUser.Machine X86.Syntax CallSetup Census.Prov
open Sub.Kept Sub.Kept.SlotLoops

variable {b : Nat} {rP rC : Reg}

private theorem bodyScrub_successorPtr (F : ScrubS b rP rC)
    (keeps : ∀ p ∈ bodyScrubWordSources b, regsOK { anchors := [], live := [], regs := [rP] } p = true)
    {h s w i u es} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (on : Control.selected s) (step : Engine.step P s (.run i) = .next u es)
    (source : s.RIP.toNat ∈ bodyScrubSources b) :
    0x4510c0 ≤ (u.regValue rP).toNat ∧ (u.regValue rP).toNat ≤ 0x5510d0 := by
  simp only [bodyScrubSources, List.cons_append, List.nil_append, List.mem_cons] at source
  rcases source with ip | ip | ip | ip | rows
  · have before := (entryS F inv src on ip).1
    rw [(F.j14.step inv on ip step).2.1 rP, before]
    decide
  · obtain ⟨_, _, _, _, invA, srcA, onA, ipA, rPtr, _, _, _⟩ := backS F inv src on ip
    obtain ⟨_, sum, pos, _⟩ := a_atS F invA srcA onA ipA
    rw [(F.j25.step inv on ip step).2.1 rP, rPtr, BitVec.toNat_add]
    change 0x4510c0 ≤ (_ + 1) % 2^64 ∧ (_ + 1) % 2^64 ≤ 0x5510d0
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  · obtain ⟨_, e, _, _, _, active, atCmp, prior, facts, ⟨keep, _, _, _⟩, view⟩ :=
      prev_step_with_src inv src on ip F.p33 F.j31
    have before := b_atS F prior facts active (by omega) (by omega)
    rw [(F.s33.step inv on ip step).2.2 rP (by simp), reg_of_cap view rP, keep rP, before.2]
    omega
  · obtain ⟨pre, e, _, _, invC, srcC, onC, ipC, rPtr, _, _⟩ := loopS F inv src on ip
    obtain ⟨⟨lo, hi, _⟩, bound⟩ :=
      c_end_indS F pre.length (Nat.le_refl _) invC srcC onC (by omega) (by omega)
    rw [(F.j78.step inv on ip step).2.1 rP, rPtr, BitVec.toNat_add]
    change 0x4510c0 ≤ ((e.before.regValue rP).toNat + 8) % 2^64 ∧
      ((e.before.regValue rP).toNat + 8) % 2^64 ≤ 0x5510d0
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  · obtain ⟨k, member, ip⟩ := List.mem_map.mp rows
    have offsets : ∀ j ∈ [40, 43, 47, 51, 55, 59, 63], 40 ≤ j ∧ j ≤ 67 := by decide
    have limits := offsets k member
    obtain ⟨⟨lo, hi, _⟩, bound⟩ :=
      c_end_indS F h.length (Nat.le_refl _) inv src on (by omega) (by omega)
    have kept := own_regs (keeps _ rows) inv on rfl step rP (by simp)
    rw [kept]
    exact ⟨lo, by omega⟩

private theorem bodyWord_keeps : ∀ pair ∈ bodyScrubLoops,
    ∀ p ∈ bodyScrubWordSources pair.1, regsOK
      { anchors := [], live := [], regs := [pair.2] } p = true := by
  decide +kernel

theorem bodyScrubPointerStep {h s w i u es} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (on : Control.selected s) (step : Engine.step P s (.run i) = .next u es)
    (reached : ReleasePC.reached u.RIP.toNat = true)
    (pair : bodyScrubPointerPair s.RIP.toNat u.RIP.toNat = true) :
    HoldsAt gateTable (h ++ [⟨s, .run i, u, es⟩]) u (ThreadContext.capture u) := by
  obtain ⟨⟨b, reg⟩, listed, both⟩ := List.any_eq_true.mp pair
  obtain ⟨source, target⟩ := Bool.and_eq_true_iff.mp both
  have saved : PhaseR14SlotSrc := SaveCalls.phaseR14Slot_src outputSpill
  have keeps := bodyWord_keeps _ listed
  have inRange : 0x4510c0 ≤ (u.regValue reg).toNat ∧ (u.regValue reg).toNat ≤ 0x5510d0 := by
    have pos := List.contains_iff_mem.mp source
    simp only [bodyScrubLoops, List.mem_cons, List.mem_nil_iff, or_false] at listed
    rcases listed with eq | eq | eq | eq <;> cases eq
    · exact bodyScrub_successorPtr (scrub_400dcaS saved) keeps inv src on step pos
    · exact bodyScrub_successorPtr (scrub_400edfS saved) keeps inv src on step pos
    · exact bodyScrub_successorPtr (scrub_40100cS saved) keeps inv src on step pos
    · exact bodyScrub_successorPtr (scrub_4010efS saved) keeps inv src on step pos
  exact rangeDispLanding target reached inRange ⟨_, rfl, rfl⟩ (by decide)

open Pid1Entries.Scrub in
theorem sessionWipePointerStep {h s w i u es} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (on : Control.selected s) (step : Engine.step P s (.run i) = .next u es)
    (reached : ReleasePC.reached u.RIP.toNat = true)
    (pair : sessionWipePointerPair s.RIP.toNat u.RIP.toNat = true) :
    HoldsAt gateTable (h ++ [⟨s, .run i, u, es⟩]) u (ThreadContext.capture u) := by
  simp only [sessionWipePointerPair, Bool.and_eq_true, List.contains_iff_mem] at pair
  have sources : ∀ pc ∈ reachedSlice 0x40108a 0x4010e6, pc ∈ srcNat := by decide +kernel
  have targets : ∀ pc ∈ reachedSlice 0x401091 0x4010d8, shapeTable.lookup pc = some (.reg .sess) ∧
      rangeDispPointer pc .rax 0x5510e1 0x55470f FixedObject.session.objectBound 0x44e040 = true := by
    decide +kernel
  have length : ∀ {h s w}, Invariant installed h s w → SourceFacts h s → Control.selected s →
      s.RIP = 0x4010ef → (s.regValue .r14).toNat ≤ 0x100010 :=
    scrubLength_src (SaveCalls.phaseR14Slot_src outputSpill)
  have initial := inv_ofS length inv src _ (Control.activeContext on.1 on.2)
  have next := allStepsAt (sources _ pair.1) inv on step rfl initial
    (fun ip => length inv src on (BitVec.eq_of_toNat_eq ip))
  obtain ⟨row, checked⟩ := targets _ pair.2
  have live := source row next
  change 0x5510e1 ≤ (u.regValue .rax).toNat ∧ (u.regValue .rax).toNat < 0x554722 ∧
    ((u.regValue .rax).toNat - 0x5510e1) % 19 = 0 at live
  exact rangeDispLanding checked reached ⟨live.1, by omega⟩ ⟨_, rfl, rfl⟩ (by decide)

end ProvableZdr.Gate.Proof.Pid1Prov
