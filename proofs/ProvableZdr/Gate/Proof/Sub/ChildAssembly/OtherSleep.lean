import ProvableZdr.Gate.Proof.Sub.ChildAssembly.OtherSleepCore
import ProvableZdr.Gate.Proof.Sub.ChildAssembly.PostForkNumbers

/-! # `NotOtherSleep` for `SleepSite` on the main proof's facts

The row `otherSleepRow` and its static facts are in `OtherSleepCore.lean`; `OtherSleepSrc.lean`
proves the same at a state with source facts. -/

namespace ProvableZdr.Gate.Proof.Sub.ChildAssembly
open Spec Spec.Gate LinuxUser LinuxUser.Machine CallSetup Census.Prov
open Sub.Kept Sub.Pid1OpenSites.Launch

namespace OtherSleep
open PostFork

theorem holds {h s w} (inv : Invariant installed h s w) : otherSleepRow.Holds h s :=
  Row.holds_regs otherSleepRow otherSleepRow_closed (fun _ m => nomatch m) rfl
    (fun _ m => nomatch m) inv

end OtherSleep


open PostFork OtherSleep in
/-- `SleepSite`'s `NotOtherSleep`: after the fork call, a saved launch sleep was not issued from
`gate_cleanup` (0x400951) or from the reply pacing (0x400f56). -/
theorem notOtherSleep : ∀ {h s w task entry}, Invariant installed h s w →
    SavedCall h s task entry 230 → ¬ Prepare h s →
    ¬ [0x400951] <+: Sub.Kept.callSites h ∧ ¬ [0x400f56] <+: Sub.Kept.callSites h := by
  intro h s w task entry inv saved notPrep
  have mi := reached_machineInv inv
  have carries : Coverage.Carries task.phase entry := by
    rcases saved.saved with ph | ⟨wait, ph⟩
    · exact .inl ph
    · exact .inr (.inl ⟨wait, ph⟩)
  obtain ⟨site, ret, regs, _⟩ := Sub.Pid1Stack.measured_of_carries mi saved.found carries
  have rip : (Pid1Prov.savedIssueContext entry).RIP = site := by
    change entry.returnPoint.rip - (2 : BitVec 64) = site
    rw [ret]
    exact BitVec.add_sub_cancel _ _
  have row : (site.toNat, 230) ∈ Coverage.syscallRows := saved.number ▸ regs.row
  have siteNat : site.toNat = 0x400349 :=
    (by decide +kernel : ∀ x ∈ Coverage.syscallRows, x.2 = 230 → x.1 = 0x400349) _ row rfl
  have off : (enterSite s).isSome = false := by
    unfold enterSite
    rcases saved.saved with ph | ⟨wait, ph⟩ <;>
      simp [saved.found, ph, Task.Phase.isUser]
  obtain ⟨t, hT, hd⟩ := header_of_site saved.site off
  have none_ : ∀ c, (⟨0x400330, 0x40034b, [c]⟩ : Span) ∈ otherSleepRow.live →
      ¬ [c] <+: Sub.Kept.callSites h := by
    intro c mem pre
    have since := OtherSleep.holds inv _ (.inr ⟨task, entry, saved.found, carries, rfl⟩)
      ⟨_, mem, by
          show (0x400330 : Nat) ≤ (Pid1Prov.savedIssueContext entry).RIP.toNat
          rw [rip, siteNat]
          decide,
        by
          show (Pid1Prov.savedIssueContext entry).RIP.toNat ≤ 0x40034b
          rw [rip, siteNat]
          decide, pre⟩
    rcases launch_rip hT with l | f | n
    · exact notPrep (by
        unfold Prepare
        rw [hd]
        exact congrArg some (BitVec.eq_of_toNat_eq l))
    · exact header_of_since since OtherSleep.anchors rfl off hd (by rw [f]; decide +kernel)
        (by rw [f]; exact OtherSleep.away_fork)
    · exact header_of_since since OtherSleep.anchors rfl off hd (by rw [n]; decide +kernel)
        (by rw [n]; exact OtherSleep.away_noChild)
  exact ⟨none_ _ (by decide), none_ _ (by decide)⟩

end ProvableZdr.Gate.Proof.Sub.ChildAssembly
