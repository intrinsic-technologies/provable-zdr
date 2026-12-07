import ProvableZdr.Gate.Proof.Sub.Port.BootLedger

namespace ProvableZdr.Gate.Proof.Sub.EmitCuts.BootReturn
open Spec Spec.Gate LinuxUser CallSetup

/-- Recover the boot ledger by supplying the machine, table rows and transfers
at the source of each earlier edge. -/
theorem ledgerFromPrefix {h s w} (inv : Invariant installed h s w) (mi : MachineInv s)
    (archive : ∀ {pre x tail}, h = pre ++ x :: tail →
      Kept.Parts pre x.before ∧ PriorTransfers pre) : Boot.BootLedger h s := by
  induction inv.reached generalizing w with
  | boot ok loaded => exact Boot.bootLedger_init ok loaded
  | @snoc pre t d u es _ step ih =>
    let x : Edge := ⟨t, d, u, es⟩
    obtain ⟨v, saved⟩ := inv.prefix pre.length x (by simp [x])
    have prior : Invariant installed pre t v := by simpa [x] using saved
    have here := archive (pre := pre) (x := x) (tail := []) rfl
    have past {g : List Edge} {y : Edge} {rest : List Edge} (split : pre = g ++ y :: rest) :
        Kept.Parts g y.before ∧ PriorTransfers g :=
      archive (pre := g) (x := y) (tail := rest ++ [x]) (by simp [split, x])
    exact Boot.bootLedger_step prior here.1 (fun eq => (past eq).1) here.2
      (ih prior here.1.machine (fun eq => past eq)) mi step

end ProvableZdr.Gate.Proof.Sub.EmitCuts.BootReturn
