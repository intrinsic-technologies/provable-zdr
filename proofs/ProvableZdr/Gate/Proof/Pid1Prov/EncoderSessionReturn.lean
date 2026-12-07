import ProvableZdr.Gate.Proof.Pid1Prov.PointerCaller
import ProvableZdr.Gate.Proof.Sub.Kept.SessionSrc
import ProvableZdr.Gate.Census.Prov.RegionTable

namespace ProvableZdr.Gate.Proof.Pid1Prov
open Spec Spec.Gate LinuxUser LinuxUser.Machine Census Census.Prov CallSetup Sub.Kept

/-- The bytes encoder restores the session base before returning to the dispatcher. -/
theorem encoderSessionReturn {h s w i u es} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (on : Control.selected s) (ip : s.RIP.toNat = 0x406577)
    (dst : u.RIP.toNat = 0x402eb0) (step : Engine.step P s (.run i) = .next u es)
    (reached : ReleasePC.reached u.RIP.toNat = true) :
    HoldsAt gateTable (h ++ [⟨s, .run i, u, es⟩]) u (ThreadContext.capture u) := by
  obtain ⟨f, head, row⟩ := selectedCaller (callee := 0x406520) inv src on
    (by rw [ip]; decide +kernel) (by rw [ip]; decide) (by decide)
  have checked : successors.all (fun q => match q.2 with
    | .call 0x406520 _ => Session.rbxRow.live.any (fun p => p.has 0x406577 && p.chain == [q.1])
    | _ => true) = true := by decide +kernel
  obtain ⟨p, pm, bounds⟩ := List.any_eq_true.mp (List.all_eq_true.mp checked _ row)
  simp only [Bool.and_eq_true] at bounds
  obtain ⟨atPC, tag⟩ := bounds
  obtain ⟨lo, hi⟩ := Span.has_iff.mp atPC
  obtain ⟨rest, stack⟩ := List.head?_eq_some_iff.mp head
  have live : onSpan h (ThreadContext.capture s) p := by
    refine ⟨ip ▸ lo, ip ▸ hi, ?_⟩
    rw [beq_iff_eq.mp tag, callSites, stack, List.map_cons]
    exact ⟨_, rfl⟩
  have base := Session.Src.rbx_at _ (Nat.le_refl _) inv src (ThreadContext.capture s)
    (here_capture on) ⟨p, pm, live⟩
  have keep := own_regs (r := {anchors := [], live := [], regs := [.rbx]})
    (by rw [ip]; decide +kernel) inv on rfl step .rbx (by simp)
  exact sessionIngressLanding (ctx := ThreadContext.capture u) reached
    (by change u.RIP.toNat ∈ sessionIngress; rw [dst]; decide) (keep.trans base)
    (by change ∀ f ∈ sealValues u.RIP.toNat, _; rw [dst, show sealValues 0x402eb0 = [] by decide]; simp)

end ProvableZdr.Gate.Proof.Pid1Prov
