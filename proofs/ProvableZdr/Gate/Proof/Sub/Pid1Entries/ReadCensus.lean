import ProvableZdr.Gate.Proof.Sub.Pid1Entries.LoadEntry
import ProvableZdr.Gate.Proof.PublicSiteCensus

/-! # The call census of the read site (`WireSiteSteps MachineInv .readFrame 0`)

At the read-frame site every completed PID-1 call is a `read` (number 0), and every call-free
decision is silent or a child-exit notification. This is the census that
`GateContract.readHeaderBody.otherStep` needs (`readHeaderBody_otherStep`).

* Call-free decisions: the shared census `Receive.site_census_of_not_exec`.
* Completed calls: `site_call_origin` traces the call to the SYSCALL that issued it, at a state
  whose site is still the read-frame site with PID 1 selected. There the read-section walk's
  control layer (`Skel.region`) keeps PID 1's PC in `regionPCs`, whose only SYSCALL is the read
  wrapper's `0x4000ce` (`readSiteIssue_of`); its syscall-table row is `(0x4000ce, 0)`.

This follows `public_wire_site_steps` (`PublicSiteCensus.lean`), the census of the two public send
sites. The `_of` forms take the walk's `Premises` (and the reached states' `MachineInv`); the
plain forms use `walkPremises` and `reached_machineInv`. -/

namespace ProvableZdr.Gate.Proof.Pid1Entries
open Spec Spec.Gate LinuxUser LinuxUserPrelude CallSetup Contracts.Wire

set_option maxRecDepth 32768 in
/-- The only SYSCALL among `regionPCs` is the read wrapper's. -/
theorem region_syscalls : (regionPCs.all fun n =>
    !(syscallPCs.any fun x => x.toNat == n) || n == 0x4000ce) = true := by
  decide +kernel

/-- A selected PID 1 at a SYSCALL in the read-frame site is at the read wrapper's SYSCALL. -/
theorem readSiteIssue_of (p : Premises) {h : List Edge} {s : KernelState} {w : Cursor}
    (inv : Invariant installed h s w) (site : siteAt h s = .readFrame)
    (active : Control.selected s) (sys : s.RIP ∈ syscallPCs) : s.RIP = 0x4000ce := by
  have reg := (skel p inv).region site _ (Control.activeContext active.1 active.2)
  change s.RIP.toNat ∈ regionPCs at reg
  have ok := List.all_eq_true.mp region_syscalls _ reg
  have hit : (syscallPCs.any fun x => x.toNat == s.RIP.toNat) = true :=
    List.any_eq_true.mpr ⟨s.RIP, sys, beq_self_eq_true _⟩
  rw [hit] at ok
  simp only [Bool.not_true, Bool.false_or, beq_iff_eq] at ok
  exact BitVec.eq_of_toNat_eq (by rw [ok]; rfl)

/-- The read site's census: call-free decisions are silent or child-exit notifications, and every
completed call is a `read`. -/
theorem readWireSiteSteps_of (p : Premises)
    (machine : ∀ {h s w}, Invariant installed h s w → MachineInv s) :
    WireSiteSteps MachineInv .readFrame 0 := by
  intro h s w d u es inv mi net turn atSite step
  have parent : Site.readFrame ≠ .launch := by decide
  refine ⟨Receive.site_census_of_not_exec parent (fun _ m t => m.pid1.settled.not_exec t)
    inv mi net turn atSite step, ?_⟩
  intro c call other
  have pid := site_actor atSite parent c.tid (call_actor call)
  obtain ⟨pre, issue, _, _, pc, _, source, tag, _, selected, eq, regs⟩ :=
    site_call_origin inv mi call pid
      (fun span => savedEntryIssue_of_machine @machine inv span)
  have marker := tag.trans (gateSite_parent_of_ne_launch atSite parent)
  have measured : issue.before.RIP = 0x4000ce :=
    readSiteIssue_of p source marker selected (eq ▸ regs.site)
  have table : ∀ row ∈ Coverage.syscallRows, row.1 = 0x4000ce → row.2 = 0 := by decide +kernel
  exact (other (table _ regs.row (congrArg BitVec.toNat (eq.symm.trans measured)))).elim

/-- **The read site's census**, with the main proof's walk premises. -/
theorem readWireSiteSteps : WireSiteSteps MachineInv .readFrame 0 :=
  readWireSiteSteps_of walkPremises @reached_machineInv

end ProvableZdr.Gate.Proof.Pid1Entries
