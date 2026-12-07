import ProvableZdr.Gate.Proof.Sub.Port.BootEmission.Marker
import ProvableZdr.Gate.Proof.Sub.Kept.OfInv
import ProvableZdr.Gate.Proof.Sub.Kept.ReplyOrigin

namespace ProvableZdr.Gate.Proof.Boot
open Spec Spec.Gate LinuxUser LinuxUserPrelude CallSetup
open LinuxUser.Machine

private theorem wrapper_returns_off_site :
    syscallPCs.all (fun pc => decide ((pc + 2).toNat ∉ Sub.Kept.sitePCs)) = true := by
  decide +kernel

/-- A boot reply or resume may complete the carried entry at its wrapper RET.
Every measured syscall continuation lies outside the site headers. -/
theorem carried_call_source {h s w d u es task entry}
    (inv : Invariant installed h s w) (mi : MachineInv s)
    (site : siteAt h s = .boot) (st : BootState h s)
    (step : Engine.step P s d = .next u es) (notRun : ∀ i, d ≠ .run i)
    (found : s.external.task? pid1 = some task) (holds : Coverage.Carries task.phase entry) :
    Carried h s w d u es task entry ∧ (callers h ∈ markerChains ∨ callers h ∈ socketChains) := by
  have parts := Sub.Kept.parts_of_inv inv
  have notOwn (i) (eq : d = .run i) : ¬ Control.selected s := fun _ => notRun i eq
  have enter : enterSite u = none := by
    apply Classical.byContradiction
    intro marked
    obtain ⟨selected, sitePc⟩ := Sub.Kept.enterSite_some marked
    have visible := (Census.nonPid1Frame_step Sub.Pid1Stack.handlers inv mi step notOwn).1.visible
      _ (Control.activeContext selected.1 selected.2)
    rcases visible with prev | ⟨source, saved, v, row, carries, context⟩
    · rw [scrub_none_of_carries found holds] at prev
      contradiction
    · obtain rfl := Option.some.inj (row.symm.trans found)
      have sameEntry : saved = entry := Carries.unique carries holds
      subst saved
      obtain ⟨pc, ret, regs, _, _⟩ := Sub.Pid1Stack.measured_of_carries mi found holds
      have off := of_decide_eq_true (List.all_eq_true.mp wrapper_returns_off_site _ regs.site)
      have rip : u.RIP = (entry.complete v).RIP := congrArg ThreadContext.RIP context
      rw [rip, Census.syscallComplete_rip, ret] at sitePc
      exact off sitePc
  have k : Carried h s w d u es task entry :=
    ⟨inv, parts, Sub.Kept.past_of_inv inv, machineInv_step inv mi step, st, site, enter, step, notOwn,
      found, holds, Pid1Phase.prior_transfers inv⟩
  obtain ⟨_, sys, blocked, interrupted⟩ := st.rows.2 task found
  refine ⟨k, ?_⟩
  rcases holds with phase | ⟨wait, phase⟩ | ⟨code, phase⟩
  · exact carried_chain inv parts found (.inl phase) (sys entry phase)
  · exact carried_chain inv parts found (.inr (.inl ⟨wait, phase⟩)) (blocked entry wait phase)
  · exact carried_chain inv parts found (.inr (.inr ⟨code, phase⟩)) (interrupted entry code phase)

end ProvableZdr.Gate.Proof.Boot
