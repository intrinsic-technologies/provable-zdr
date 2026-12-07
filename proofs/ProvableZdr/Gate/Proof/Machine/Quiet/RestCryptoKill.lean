import ProvableZdr.Gate.Census.LiveCryptoDF
import ProvableZdr.Gate.Proof.Machine.Quiet.RestParent

namespace ProvableZdr.Gate.Proof.QuietRest
open Spec Spec.Gate LinuxUser LinuxUserProofs

/-- A certified crypto instruction lies outside the parent's child window. Its successor
is another crypto instruction or one of the recorded crypto returns, both away from kill. -/
theorem crypto_visible {h s w i u es} (inv : Invariant installed h s w)
    (live : Control.LiveCrypto h s) (sel : Control.selected s)
    (step : Engine.step P s (.run i) = .next u es) :
    KillCtx (h ++ [⟨s,.run i,u,es⟩]) u (Machine.ThreadContext.capture u) ∧
      (outstandingChild h ≠ none → ChildWindow u.RIP.toNat) := by
  letI : X86.Machine.Bindings := Platform.Profile.bindings 0
  have next := (Census.LiveCryptoDF.liveCrypto_step_core inv live sel step).2.2.2.2.2
  have clear : u.RIP.toNat ∉ ReleasePC.killCalls ∧ u.RIP.toNat ≠ ReleasePC.killSyscall := by
    rcases next with ⟨_, outside⟩ | ⟨_, e, _, _, ret, _, call, _, _, _, pc, _, _, _, hi⟩
    · simp only [ReleasePC.killCalls, List.mem_cons, List.not_mem_nil, or_false, ReleasePC.killSyscall]
      omega
    · have row : ∀ r ∈ ReleasePC.cryptoCalls,
            r.2.2 ∉ ReleasePC.killCalls ∧ r.2.2 ≠ ReleasePC.killSyscall := by decide +kernel
      have address : u.RIP.toNat = ret := by
        rw [pc]
        change ret % (2 ^ 64) = ret
        exact Nat.mod_eq_of_lt (by omega)
      rw [address]
      exact row _ call.call
  refine ⟨⟨fun hit => (clear.1 hit).elim, fun hit => (clear.2 hit).elim⟩, ?_⟩
  intro child
  obtain ⟨tid, tracked⟩ := Option.ne_none_iff_exists'.mp child
  have window := inv.endpoint.refined.lifetime.parent tid tracked sel.1 sel.2
  obtain ⟨_, _, _, im, _, _, _, cert, _, _, ram, _, _, atState⟩ := live
  obtain ⟨_, site, _⟩ := cert.formBytes (cert.cert.covered atState sel.1)
  have outside := Census.LiveCryptoDF.crypto_site_outside_gate im site
  have pc : ram.RIP = s.RIP := (cert.active atState sel.1).1.rip
  rw [pc] at outside
  simp only [ChildWindow, ReleasePC.parentStart, ReleasePC.overflowCleanup, ReleasePC.noChild] at window
  omega

end ProvableZdr.Gate.Proof.QuietRest
