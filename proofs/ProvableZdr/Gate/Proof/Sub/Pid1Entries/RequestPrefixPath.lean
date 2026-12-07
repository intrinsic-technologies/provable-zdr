import ProvableZdr.Gate.Proof.Sub.Pid1Entries.RequestInputRows

namespace ProvableZdr.Gate.Proof.Pid1Entries.Request
open Spec Spec.Gate LinuxUser LinuxUser.Machine CallSetup Census CryptoBridge Sub.Kept

set_option maxRecDepth 100000

/-- The shared argument prelude, ending just before the AES call. -/
def prefixPath : InstructionPath :=
  ⟨fun j => (Receive.recordPhasePCs ++ [0x401256]).getD j 0, 29⟩

theorem prefixIncoming : NoExceptionalIncoming prefixPath :=
  NoExceptionalIncoming.of_rows (fun inv => reachedMachine inv) walkPremises.switch
    (by decide +kernel) (by decide +kernel)

theorem prefixSites : ∀ j : Fin prefixPath.steps,
    prefixPath.pc j.val ∈ Receive.recordPhasePCs ∧
    gateKeepsFrames (prefixPath.pc j.val).toNat = true ∧
    ¬ ChildWindow (prefixPath.pc j.val).toNat ∧ prefixPath.pc (j.val+1) ≠ 0x400000 := by
  decide +kernel

def inputRegion : Row where
  anchors := []
  live := []
  bytes := inputBytes

private theorem stores : WriteCensus.All.allEntries.all (fun row =>
    !Receive.recordPhasePCs.contains row.1 || writeOK inputRegion row.1.toNat row.2) = true := by
  decide +kernel

theorem prefixBytes {h s w i u es} (inv : Invariant installed h s w) (sel : Control.selected s)
    (pos : s.RIP ∈ Receive.recordPhasePCs) (st : Engine.step P s (.run i) = .next u es) :
    ∀ a, 0x451060 ≤ a → a < 0x5510d8 → Control.gateByte u a = Control.gateByte s a := by
  have marked : Receive.recordPhasePCs.all (fun p => ReleasePC.reached p.toNat) = true := by decide +kernel
  have keep := own_bytes_of_ok (r := inputRegion) inv (parts_of_inv inv) (past_of_inv inv) sel
    (List.all_eq_true.mp marked _ pos) (fun wk mem => by
      have ok := List.all_eq_true.mp stores (s.RIP, wk) mem
      simpa [pos] using ok) st
  exact fun a lo hi => keep a ⟨_, List.mem_singleton_self _, lo, hi⟩

end ProvableZdr.Gate.Proof.Pid1Entries.Request
