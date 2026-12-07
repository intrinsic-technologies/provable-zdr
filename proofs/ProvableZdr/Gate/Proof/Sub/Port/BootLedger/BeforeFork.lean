import ProvableZdr.Gate.Census.Prov.WrapperCaller
import ProvableZdr.Gate.Contracts.Boot.Prefix
import ProvableZdr.Gate.Contracts.Launch.ForkCallOrigin
import ProvableZdr.Gate.Proof.Faithful.AttemptBoundaries
import ProvableZdr.Gate.Proof.Machine.ForkHistory

namespace ProvableZdr.Gate.Proof.Boot
open Spec Spec.Gate LinuxUser CallSetup Census Census.Prov

/-- A prefix ending in the boot site has no recorded parent fork. The measured caller
of the fork wrapper crosses the launch site before the call can be observed. -/
theorem beforeFork {h s w} (inv : Invariant installed h s w) (site : siteAt h s = .boot)
    (transfers : PriorTransfers h) (machines : ∀ e ∈ h, MachineInv e.before) :
    AttemptPriorForksFail h := by
  let A := fun pre : List Edge => PriorTransfers pre ∧ ∀ x ∈ pre, enterSite x.before = none
  have restrict : ∀ pre tail, A (pre ++ tail) → A pre := by
    intro pre tail past
    refine ⟨?_, fun e member => past.2 e (List.mem_append_left _ member)⟩
    intro front e back split
    exact past.1 (pre := front) (post := back ++ tail) (by simp [split])
  intro e member c seen parent fork _ _
  obtain ⟨pre,tail,split⟩ := List.append_of_mem member
  obtain ⟨v,archive⟩ := inv.prefix pre.length e (by simp [split])
  have prior : Invariant installed pre e.before v := by simpa [split] using archive
  have here := machines e member
  rcases fork_observation_origin seen parent fork with
    ⟨_, _, call, _, nr⟩ | ⟨_, _, _, _, _, found, blocked, nr⟩
  · exfalso
    have before : A pre := restrict pre (e :: tail) (split ▸
      (show A h from ⟨transfers, ((siteAt_boot_iff h s).mp site).2⟩))
    apply ForkHistory.forkPending_of_issue (R := fun _ _ => False) (A := A)
      (fun front x => restrict front [x]) ?_ (fun _ impossible => impossible) prior here
      (fun x mem => machines x (split ▸ List.mem_append_left _ mem)) before call
      (BitVec.eq_of_toNat_eq nr)
    intro past state cursor i u es previous arch pmi _ active pc _ _ _
    let b := (0x400214, Wrappers.pre400214)
    obtain ⟨_, ⟨f, top, _, source, _, _⟩, _⟩ :=
      callerAtIssue (b := b) (by decide +kernel) (by decide) previous arch.1 pmi active
        (by rw [pc]; rfl)
    have single : gateDirectSources (wrapperEntryPC b).toNat = [0x4037a5] := by decide +kernel
    have loc := List.mem_singleton.mp (single ▸ source)
    obtain ⟨mem, _, _, caller, _, _⟩ := callStack_origin (List.mem_of_head? top)
    have launch : enterSite f.edge.before = some .launch := by
      simp only [enterSite, caller.1, caller.2, loc] <;> decide +kernel
    rw [arch.2 f.edge mem] at launch
    contradiction
  · exact (here.pid1Ctx.blocked_number found blocked nr).elim

end ProvableZdr.Gate.Proof.Boot
