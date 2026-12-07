import ProvableZdr.Gate.Census.Prov.SpillRows
import ProvableZdr.Gate.Census.Prov.IssueSpillFrame
import ProvableZdr.Gate.Proof.Pid1Prov.Spill

namespace ProvableZdr.Gate.Proof.Pid1Prov
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs LinuxUserProofs.Bridge
open Census Census.Prov CallSetup WriteCensus

set_option maxRecDepth 8192

theorem sessionSpillStep {h s w i u es} (inv : Invariant installed h s w) (on : Control.selected s)
    (from_ : s.RIP.toNat ∈ spillLive ∨ s.RIP = 0x403920) (to_ : u.RIP.toNat ∈ spillLive)
    (facts : HoldsAt gateTable h s (ThreadContext.capture s)) (run : Engine.step P s (.run i) = .next u es)
    (reached : ReleasePC.reached u.RIP.toNat = true) :
    HoldsAt gateTable (h ++ [⟨s,.run i,u,es⟩]) u (ThreadContext.capture u) := by
  apply spillLanding (ctx := ThreadContext.capture u) reached to_ (extra := by
    have noR15 : ∀ n ∈ spillLive, n ∉ sealR15Sites := by decide +kernel
    have subset : ∀ n ∈ spillLive, n ∈ sealSpillSites := by decide +kernel
    have sealTarget : ∀ n ∈ spillLive, sealValues n = [sealWord] := by
      intro n member
      have noSeal := noR15 n member
      have hasSeal := subset n member
      simp [sealValues, noSeal, hasSeal]
    intro f mem
    change f ∈ sealValues u.RIP.toNat at mem
    rw [sealTarget _ to_] at mem
    obtain rfl := List.mem_singleton.mp mem
    have sourceWord := sealWord_of_table (by
      cases from_ with
      | inl live => exact subset _ live
      | inr store => change s.RIP.toNat ∈ sealSpillSites; rw [store]; decide) facts
    have preserved := IssueSpill.output_kept inv on (from_.elim
      (fun live => Or.inl live)
      (fun store => Or.inr (by simpa [store]))) sourceWord run
    exact sealWord_iff.mpr preserved)
  cases from_ with
  | inl live => exact sessionSpill_kept inv on live run (sessionWord_of_table live facts)
  | inr store =>
    have atStore : s.RIP.toNat ∈ sessionIngress := by rw [store]; decide
    have base : s.regValue .rbx = 0x44e040 := sessionIngressBase_of_table atStore facts
    have saved := spill_store inv.endpoint.refined.machine on store run
    rw [base, show (0x44e040 : BitVec 64).toNat = 0x44e040 by decide] at saved
    exact saved

theorem sessionReloadStep {h s w i u es} (inv : Invariant installed h s w) (on : Control.selected s)
    (load : s.RIP = 0x405cf9) (to_ : u.RIP.toNat ∈ sessionIngress)
    (facts : HoldsAt gateTable h s (ThreadContext.capture s)) (run : Engine.step P s (.run i) = .next u es)
    (reached : ReleasePC.reached u.RIP.toNat = true) :
    HoldsAt gateTable (h ++ [⟨s,.run i,u,es⟩]) u (ThreadContext.capture u) := by
  have base := spill_reload inv.endpoint.refined.machine on load run
    (v := (0x44e040 : BitVec 64))
    (sessionWord_of_table (by change s.RIP.toNat ∈ spillLive; rw [load]; decide) facts)
  have sealWordAt := sealWord_of_table (by change s.RIP.toNat ∈ sealSpillSites; rw [load]; decide) facts
  have output : WordAt u (Control.phaseSP + 0x1c8) 0x5510f1 := by
    have frame := (W4011a0P19.write_region (0x405cf9, .none) (by decide)
      inv on load run).1
    refine ⟨sealWordAt.1, sealWordAt.2.1, fun j small => (frame _ (by simp [WriteKind.MayWrite])).trans
      (sealWordAt.2.2 j small)⟩
  have dst : u.RIP.toNat = 0x405d01 := by
    have dstEq : u.RIP = 0x405d01 := (F4011a0P19.step405cf9 inv on load run).2.2.1
    simpa using congrArg BitVec.toNat dstEq
  have only : sealValues u.RIP.toNat = [sealWord] := by rw [dst]; decide
  apply sessionIngressLanding (ctx := ThreadContext.capture u) reached to_ base (extra := by
    intro f mem
    change f ∈ sealValues u.RIP.toNat at mem
    rw [only] at mem
    obtain rfl := List.mem_singleton.mp mem
    exact sealWord_iff.mpr output)

end ProvableZdr.Gate.Proof.Pid1Prov
