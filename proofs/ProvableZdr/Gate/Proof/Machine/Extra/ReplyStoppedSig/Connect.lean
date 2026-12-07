import ProvableZdr.Gate.Proof.Machine.Extra.ReplyStoppedSig.ConnectStopped
import ProvableZdr.Gate.Proof.Sub.Port.BootLedger

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases
open Spec Spec.Gate LinuxUser Boot Sub.Kept

/-- The accepted boot ledger can be replayed using only the source archive carried by Stopped. -/
theorem connectLedger {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s) :
    BootLedger h s := by
  suffices key : ∀ n {h s w}, h.length ≤ n → Invariant installed h s w → SourceFacts h s →
      BootLedger h s from key _ (Nat.le_refl _) inv src
  intro n
  induction n with
  | zero =>
    intro h s w len inv src
    cases inv.reached with
    | boot ok loaded => exact bootLedger_init ok loaded
    | snoc => simp at len
  | succ n ih =>
    intro h s w len inv src
    cases inv.reached with
    | boot ok loaded => exact bootLedger_init ok loaded
    | @snoc hist prev d _ es _ step =>
      have short : hist.length ≤ n := by simp at len; omega
      obtain ⟨v, arch⟩ := inv.prefix hist.length ⟨prev,d,s,es⟩ (by simp)
      have prior : Invariant installed hist prev v := by simpa only [List.take_left] using arch
      have before := src_prefix src (pre := hist) (e := ⟨prev,d,s,es⟩) (tail := []) rfl
      exact bootLedger_step prior (parts_of_src before) (past_of_src before) before.extra.transfers
        (ih short prior before) src.machine step

theorem connectStopped : Stopped 42 := connectStopped_of_ledger connectLedger

end ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases
