import ProvableZdr.Gate.Contracts.Wire.BootScheduler

namespace ProvableZdr.Gate.Proof.Boot
open Spec Spec.Gate LinuxUser

private theorem enter_ne_boot (s : KernelState) : enterSite s ≠ some .boot := by
  unfold enterSite
  repeat' split
  all_goals decide

private theorem keep_boot (s : KernelState) (old : Site) :
    (enterSite s).getD old = .boot ↔ enterSite s = none ∧ old = .boot := by
  cases found : enterSite s with
  | none => simp
  | some next =>
    have diff : next ≠ .boot := fun eq => enter_ne_boot s (eq ▸ found)
    simp [diff]

private theorem fold_boot (h : List Edge) (old : Site) :
    h.foldl (fun site e => (enterSite e.before).getD site) old = .boot ↔
      old = .boot ∧ ∀ e ∈ h, enterSite e.before = none := by
  induction h generalizing old with
  | nil => simp
  | cons e es ih => simp [ih, keep_boot, and_left_comm, and_assoc]

/-- A boot prefix has never crossed a named post-boot entry. This recovers
the full history test from the current site alone. -/
theorem siteAt_boot_iff (h : List Edge) (s : KernelState) :
    siteAt h s = .boot ↔ enterSite s = none ∧ ∀ e ∈ h, enterSite e.before = none := by
  simp [siteAt, keep_boot, fold_boot]

end ProvableZdr.Gate.Proof.Boot
