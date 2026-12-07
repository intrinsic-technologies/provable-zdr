import ProvableZdr.Gate.Proof.WriteSiteRows

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser Contracts.Wire CallSetup

/-- A scalar-only site can be assembled as soon as its own instruction rows
are checked. The context saved by the first SYSCALL covers credit retries. -/
theorem scalar_writing_site_emission {site : Site} (writes : site.writes)
    (issue : ∀ {h s w}, Invariant installed h s w → siteAt h s = site → Control.selected s →
      s.RIP ∈ syscallPCs → s.RIP = 0x40016e)
    (introduces : ∀ {h entry pre first delay s w}, Invariant installed h s w →
      Contracts.Reply.EntryInterval h entry pre first delay →
      ∃ pc, parentInstruction first = some pc ∧ entry.returnPoint.rip = pc + 2)
    (silent : ∀ {h s w d u es}, Invariant installed h s w → MachineInv s →
      NetworkDecision d = false → engineTurn s d = false → gateSite h s d = site →
      Engine.step P s d = .next u es → (Edge.mk s d u es).call = none → ¬ Emitting h s d ∨ NotifyEdge s d)
    (history : PendingWriteHistory) (retained : WriteWaitDescriptorRetained) : SiteEmission MachineInv site := by
  intro h s w d u es inv mi network turn atSite step emitting
  have off := Site.writes_ne_launch writes
  have owner := gateSite_parent_of_ne_launch atSite off
  cases call : (Edge.mk s d u es).call with
  | none =>
    rcases silent inv mi network turn atSite step call with quiet | notify
    · exact (quiet emitting).elim
    · obtain ⟨_,facts⟩ := mi.procs
      have pending := notify.2.1
      rw [facts.noNotification] at pending
      cases pending
  | some c =>
    have actor := call_actor call
    have pid : c.tid = pid1 := by
      apply Classical.byContradiction
      intro child
      exact off (atSite.symm.trans (by simp [gateSite,actor,child]))
    obtain ⟨pre,first,delay,prior,pc,_,source,tag,_,selected,eq,regs⟩ :=
      site_call_origin inv mi call pid (fun span => introduces inv span)
    have measured := issue source (tag.trans owner) selected (eq ▸ regs.site)
    have table : ∀ row ∈ Coverage.syscallRows, row.1 = 0x40016e → row.2 = 1 := by decide +kernel
    exact writing_call_post writes inv mi owner history retained step call pid
      (table _ regs.row (congrArg BitVec.toNat (eq.symm.trans measured)))

end ProvableZdr.Gate.Proof
