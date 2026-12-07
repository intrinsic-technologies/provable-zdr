import ProvableZdr.Gate.Contracts.Reply.PacketEntry

namespace ProvableZdr.Gate.Contracts.Reply
open Spec Spec.Gate Proof LinuxUser

/-- The saved entry at the beginning of this interval comes from its observed
SYSCALL. The same argument and number equations thus apply to every retry
in the interval, independently of which retry emitted the packet. -/
theorem EntryInterval.issued {h s w entry pre first rest}
    (history : EntryInterval h entry pre first rest) (inv : Invariant installed h s w)
    (site : SyscallSites.Site) {i : StepInputs} (ran : first.decision = .run i)
    (active : Control.selected first.before)
    (pc : first.before.RIP = BitVec.ofNat 64 site.row.syscall) :
    Engine.syscallNumber entry.context = Engine.syscallNumber (Machine.ThreadContext.capture first.before) ∧
    Engine.syscallArguments entry.context = Engine.syscallArguments (Machine.ThreadContext.capture first.before) := by
  obtain ⟨old,cut⟩ := inv.prefix pre.length first (by simp [history.split])
  have step : Engine.step P first.before (.run i) = .next first.after first.events := ran ▸ history.step
  obtain ⟨u,t,saved,atSite,_,task,phase,number,args⟩ :=
    SyscallSites.pending_entry site cut.endpoint.refined.machine active pc i
  obtain ⟨same,_⟩ := Step.Result.next.inj (atSite.symm.trans step)
  subst u
  obtain ⟨actual,found,pending | ⟨_,blocked⟩⟩ := history.after
  · obtain rfl := Option.some.inj (found.symm.trans task)
    obtain rfl := Task.Phase.syscall.inj (pending.symm.trans phase)
    exact ⟨number,args⟩
  · obtain rfl := Option.some.inj (found.symm.trans task)
    rw [phase] at blocked
    contradiction

private theorem pending_site {s entry} (held : SavedEntry s entry) : enterSite s = none := by
  obtain ⟨task,found,pending | ⟨_,blocked⟩⟩ := held
  · simp [enterSite,found,pending,Task.Phase.isUser]
  · simp [enterSite,found,blocked,Task.Phase.isUser]

/-- At a cut that still holds the same syscall entry, every preceding
blocked retry retains the release site of the issuing instruction. -/
theorem EntryInterval.site_while_saved {h s entry pre issue delay}
    (span : EntryInterval h entry pre issue delay) (held : SavedEntry s entry) :
    siteAt h s = siteAt pre issue.before := by
  have fold (xs : List Edge) (s : Site) (idle : ∀ x ∈ xs, enterSite x.before = none) :
      xs.foldl (fun site x => (enterSite x.before).getD site) s = s := by
    induction xs generalizing s with
    | nil => rfl
    | cons x xs ih =>
      rw [List.foldl_cons,idle x List.mem_cons_self]
      exact ih s fun edge mem => idle edge (List.mem_cons_of_mem _ mem)
  simp only [siteAt,pending_site held,Option.getD_none,span.split,List.foldl_append,List.foldl_cons]
  exact fold delay _ fun x mem => pending_site (span.continuous x mem).1
/-- Replies and credit retries preserve the release site of the issuing
SYSCALL for the full lifetime of its saved entry. -/
theorem EntryInterval.packet_site {h e entry pre issue delay}
    (span : EntryInterval h entry pre issue delay) (use : UsesWriteEntry e entry) :
    siteAt h e.before = siteAt pre issue.before := by
  apply span.site_while_saved
  cases use with
  | reply _ _ ref _ same =>
    obtain ⟨task,phase,_⟩ := Attempt.ref_task ref
    exact ⟨_,task,.inl (same ▸ phase)⟩
  | resume _ task found blocked => exact ⟨task,found,.inr ⟨_,blocked⟩⟩

end ProvableZdr.Gate.Contracts.Reply
