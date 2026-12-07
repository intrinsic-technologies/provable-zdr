import ProvableZdr.Gate.Proof.Sub.MTruncate.SlotAnchors

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Machine X86 X86Proofs CallSetup Census
  Census.Prov Sub.MTruncate

/-- Source-local backward walk copied from MTruncate.entry_quiet_at. It records
the absence of site headers at each earlier position of the entry context. -/
theorem entry_no_headers {h : List Edge} {s w}
    (inv : Invariant installed h s w) (record : SourceFacts h s)
    {ctx : ThreadContext} (vis : Control.scrubContext s = some ctx) (pc : ctx.RIP = 0x400000) :
    ∀ x ∈ h, enterSite x.before = none := by
  suffices ∀ n (h : List Edge) s w, h.length = n → Invariant installed h s w → SourceFacts h s →
      ∀ ctx : ThreadContext, Control.scrubContext s = some ctx → ctx.RIP = 0x400000 →
      ∀ x ∈ h, enterSite x.before = none from
    this _ h s w rfl inv record ctx vis pc
  intro n
  induction n with
  | zero =>
    intro h s w len _ _ _ _ _ x mem
    cases h with
    | nil => simp at mem
    | cons => simp at len
  | succ n ih =>
    intro h s w len inv record ctx vis pc
    obtain ⟨pre, e, rfl, len'⟩ := snoc_of_length len
    obtain ⟨sb, d, sa, es⟩ := e
    obtain ⟨_, last⟩ := Cleanup.reached_last_source inv.reached
    change s = sa at last
    subst last
    obtain ⟨c0, inv0⟩ := Receive.inv_step_source inv (front := pre) (e := ⟨sb, d, s, es⟩) (back := []) rfl
    have step := Cleanup.reached_member_step inv.reached (e := ⟨sb, d, s, es⟩)
      (List.mem_append_right _ (List.mem_singleton_self _))
    change Engine.step P sb d = .next s es at step
    change Invariant installed pre sb c0 at inv0
    have record0 := Sub.Kept.src_prefix record (pre := pre) (e := ⟨sb, d, s, es⟩) (tail := []) rfl
    have mi := record0.machine
    have back : ∃ ctx0, Control.scrubContext sb = some ctx0 ∧ ctx0.RIP = 0x400000 := by
      cases hpi : parentInstruction ⟨sb, d, s, es⟩ with
      | none =>
        cases hb : Control.scrubContext sb with
        | some ctx0 =>
          have kept := Census.idle_keeps_scrub Receive.pid1VisibleKept_closed inv0 mi step hpi hb
          rw [vis] at kept
          cases Option.some.inj kept
          exact ⟨ctx, rfl, pc⟩
        | none =>
          obtain ⟨q, mem, eq⟩ := hiddenContextInstall (e := ⟨sb, d, s, es⟩) inv0 mi step hb vis
          have far : syscallPCs.all (fun q => BitVec.add q 2 != 0x400000) = true := by
            decide +kernel
          have miss := List.all_eq_true.mp far q mem
          rw [eq.symm.trans pc] at miss
          simp at miss
      | some q =>
        exfalso
        obtain ⟨i, dec, sel, _⟩ := parentInstruction_source hpi
        have arrived : parentAt s 0x400000 := ⟨ctx, vis, pc⟩
        by_cases live : Control.LiveCrypto pre sb
        · rcases live_gate_arrival live step arrived (by decide) (by decide) with
            ⟨quiet, _⟩ | ⟨_, _, _, _, _, call⟩
          · rw [hpi] at quiet; cases quiet
          · exact SlotAnchors.crypto_ret_entry call.call rfl
        · have arr := (privconst% ProvableZdr.Gate.Proof.Sub.MTruncate.SlotAnchors ProvableZdr.Gate.Proof.Sub.MTruncate.arrival_any) (e := ⟨sb, d, s, es⟩) inv0 mi record0.prefixMachine step
            record0.extra.transfers dec sel live arrived
          have start : CallSetup.previousStart 0x400000 = none := by decide +kernel
          have direct : CallSetup.gateDirectSources 0x400000 = [] := by decide +kernel
          cases arr with
          | idle quiet _ => rw [hpi] at quiet; cases quiet
          | next src _ _ adj _ =>
            rw [show (0x400000 : BitVec 64).toNat = 0x400000 from rfl, start] at adj
            cases adj
          | direct lo hi enc =>
            have listed := relative_source_listed lo hi (by decide) (by decide) enc
            rw [show (0x400000 : BitVec 64).toNat = 0x400000 from rfl, direct] at listed
            cases listed
          | repeated site => exact absurd site (by decide +kernel)
          | indirect linked => exact absurd linked (by decide +kernel)
          | continuation saved => exact absurd saved (by decide +kernel)
    obtain ⟨ctx0, vis0, pc0⟩ := back
    intro x mem
    rcases List.mem_append.mp mem with old | now
    · exact ih pre sb c0 len' inv0 record0 ctx0 vis0 pc0 x old
    · rw [List.mem_singleton] at now
      subst now
      by_cases sel : Control.selected sb
      · have eq := Option.some.inj ((Control.activeContext sel.1 sel.2).symm.trans vis0)
        rw [← eq] at pc0
        change sb.RIP = 0x400000 at pc0
        simp [enterSite, sel.1, sel.2, pc0, ReleasePC.failHeaders]
        <;> decide
      · unfold Control.selected at sel
        unfold enterSite
        split
        · rfl
        · rename_i yes
          simp at yes
          exact (sel yes).elim

end ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases
