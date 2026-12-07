import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.ParentLoadCryptoWalk
import ProvableZdr.Gate.Proof.Crypto.KeySchedule
import ProvableZdr.Gate.Proof.Crypto.Messages
import ProvableZdr.Gate.Proof.Machine.Cut.Start

namespace ProvableZdr.Gate.Proof.QuietRest.ParentWire.Create
open Spec Spec.Gate LinuxUser ProvableZdr.Gate.Proof.Crypto Sub.Kept Receive CallSetup

private theorem last_state {h s} (r : Reached installed h s) (nonempty : h ≠ []) :
    h.getLast?.map Edge.after = some s := by
  cases r with
  | boot => exact (nonempty rfl).elim
  | snoc => simp

/-- At a non-boot prefix the last edge identifies the endpoint, even when a wrapper setup
quantifies over a fresh reached state for the same history. -/
private theorem source_at_prefix {h s w pre tail t} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (cut : h = pre ++ tail) (nonempty : pre ≠ []) (other : Reached installed pre t) :
    SourceFacts pre t := by
  cases tail with
  | nil =>
    rw [List.append_nil] at cut
    subst h
    have eq := Option.some.inj ((last_state inv.reached nonempty).symm.trans (last_state other nonempty))
    exact eq ▸ src
  | cons e rest =>
    obtain ⟨_,iv⟩ := inv_step_source inv cut
    have eq := Option.some.inj ((last_state iv.reached nonempty).symm.trans (last_state other nonempty))
    exact eq ▸ src_prefix src cut

/-- The six gate-caller setups needed along this one archive. The primitive contracts are supplied
by the independently checked crypto operations. -/
def LoadSiteSetups (h : List Edge) : Prop :=
  ∀ (wr : CryptoBridge.Wrapper), wr ∈ [.sec1,.ecdh,.publicKey,.extract,.expand,.openGcm] →
    ∀ {pre tail}, h = pre ++ tail → ∀ {e : Edge} {ret w},
    SourceFacts pre e.before → Invariant installed pre e.before w →
    e.before.RIP.toNat ∈ (operation wr).2.sites → CryptoCall (operation wr).2.image e ret →
    e.after.RIP.toNat = (operation wr).2.entry →
    (operation wr).2.callerLayout e ∧ (∃ args, (operation wr).2.observed e.after args) ∧
      ∀ args, (operation wr).2.observed e.after args → ∃ r, ∃ v : EntryView e.after r,
        MachineReady r ∧ (operation wr).2.valid r args ∧ Footprint v (operation wr).2.image

theorem calls_of_site_setups {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (setups : LoadSiteSetups h) : LoadCallsOn h := by
  have make (wr : CryptoBridge.Wrapper) (used : wr ∈ [.sec1,.ecdh,.publicKey,.extract,.expand,.openGcm])
      (contract : Contract (operation wr).2) : AtCallOn h (operation wr).2 := by
    refine ⟨?_,contract⟩
    intro pre tail cut e ret cw reach iv site call pc
    by_cases empty : pre = []
    · subst pre
      obtain ⟨_,_,loaded⟩ := Cut.reached_nil reach
      have entry := (boot_machine (img := Img.image) rfl loaded).entry
      rw [entry] at site
      exact (show _ ∉ (operation wr).2.sites by cases wr <;> decide +kernel) site
        |>.elim
    exact setups wr used cut (source_at_prefix inv src cut empty reach) iv site call pc
  exact ⟨make .sec1 (by simp) Crypto.sec1Decode,make .ecdh (by simp) Crypto.ecdh,
    make .publicKey (by simp) Crypto.publicKey,make .extract (by simp) Crypto.labeledExtract,
    make .expand (by simp) Crypto.labeledExpand,make .openGcm (by simp) Crypto.gcmOpen⟩

end ProvableZdr.Gate.Proof.QuietRest.ParentWire.Create
