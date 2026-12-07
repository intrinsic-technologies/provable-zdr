import ProvableZdr.Gate.LinuxLemmas.Mmap
import ProvableZdr.Gate.Proof.Sub.KfFields.ParentHost
import ProvableZdr.Gate.Contracts.Launch.ExecHistory

namespace ProvableZdr.Gate.Proof.Sub.KfFields.HostSettings
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs KernelFrame

theorem reply {h s w u a es} (inv : Invariant installed h s w) (mi : MachineInv s)
    (edge : Engine.step P s (.reply a) = .next u es) : u.external.hostFacts = s.external.hostFacts := by
  by_cases selected : s.external.current = some pid1
  · rcases Coverage.reply_cases mi.seccomp edge with ⟨_,_,notify,_⟩ | ⟨tid,cur,branch⟩
    · obtain ⟨_,facts⟩ := mi.procs
      simp [KernelData.notifyParent,facts.noNotification] at notify
    · obtain rfl : tid = pid1 := Option.some.inj (cur.symm.trans selected)
      rcases branch with ⟨call,r,pending,ran,done_⟩ | ⟨t,work,r,found,phase,ran,done_⟩ |
        ⟨t,r,found,phase,ran,done_⟩ | ⟨t,ctx,addr,r,found,phase,ran,done_⟩
      · have native := parent_raw inv mi call ran
        have handled := (KernelFrame.handlerKept mi pending ran).1
        have stored := completion_storage handled.2.1 (handler_unregistered mi call ran) handled.2.2 done_
        exact (of_stored stored).trans native
      all_goals
        have settled := (mi.pid1.settled _ found).phase
        rw [phase] at settled
        exact settled.elim
  · exact child_reply mi selected edge

theorem step {h s w u d es} (inv : Invariant installed h s w) (mi : MachineInv s)
    (edge : Engine.step P s d = .next u es) : u.external.hostFacts = s.external.hostFacts := by
  cases d with
  | reply a => exact reply inv mi edge
  | _ => exact other_step mi edge (fun _ => nofun)

private theorem from_boot {h s} (reach : Reached installed h s)
    (stable : ∀ e ∈ h, e.after.external.hostFacts = e.before.external.hostFacts) : deployed s.external := by
  induction reach with
  | boot b loaded => exact boot loaded
  | @snoc h s d u es reached run ih =>
    exact of_host (stable ⟨s,d,u,es⟩ (by simp))
      (ih (fun e found => stable e (List.mem_append_left _ found)))

/-- Both kernels use the deployed limits at engine entry. Earlier joint steps
can change VM layout and signal state while preserving the launch settings. -/
theorem atCommit {h w b req weights run loaded} {e : Edge}
    (inv : Invariant installed h e.before w) (mi : MachineInv e.before)
    (archive : ∀ edge ∈ h, MachineInv edge.before)
    (edge : Engine.step P e.before e.decision = .next e.after e.events)
    (launch : runqLaunch gateElf b req weights run loaded) :
    e.after.external.mmapMinAddrAtLeast = loaded.external.mmapMinAddrAtLeast ∧
    e.after.external.stackGuardGap = loaded.external.stackGuardGap := by
  have initial : deployed e.before.external := by
    apply from_boot inv.reached
    intro old member
    obtain ⟨n,pos⟩ := List.getElem?_of_mem member
    obtain ⟨_,source⟩ := inv.prefix n old pos
    exact step source (archive old member) (reached_edge_step inv.reached member)
  have joint := of_host (step inv mi edge) initial
  have solo := standalone launch
  exact ⟨ProvableZdr.Gate.LinuxLemmas.mmapMinAddrAtLeast_of_known (joint.1.trans solo.1.symm) solo.1,
    joint.2.trans solo.2.symm⟩

end ProvableZdr.Gate.Proof.Sub.KfFields.HostSettings
