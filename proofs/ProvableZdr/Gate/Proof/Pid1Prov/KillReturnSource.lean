import ProvableZdr.Gate.Proof.Sub.Kept.SessionErrRbx

namespace ProvableZdr.Gate.Proof.Pid1Prov
open Spec Spec.Gate LinuxUser LinuxUser.Machine CallSetup Census.Prov Sub.Kept

/-- The error-path row includes the kill wrapper under its measured caller. -/
theorem killReturnBase_of_source {h s w} (inv : Invariant installed h s w)
    (src : SourceFacts h s) : KillReturnBase h s := by
  intro on ip f head caller
  obtain ⟨tail, stack⟩ := List.head?_eq_some_iff.mp head
  have chain : [0x40399c] <+: callSites h := by
    rw [callSites, stack, List.map_cons, caller]
    exact ⟨_, rfl⟩
  apply Session.rbx_err_src inv src (ctx := ThreadContext.capture s)
    (.inl (Control.activeContext on.1 on.2))
  refine ⟨⟨0x400280, 0x400297, [0x40399c]⟩, by simp [Session.errRow, Session.errLive], ?_, ?_, chain⟩
  · change 0x400280 ≤ s.RIP.toNat
    rw [ip]; decide
  · change s.RIP.toNat ≤ 0x400297
    rw [ip]; decide

end ProvableZdr.Gate.Proof.Pid1Prov
