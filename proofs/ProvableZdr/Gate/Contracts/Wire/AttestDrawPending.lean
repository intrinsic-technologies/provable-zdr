import ProvableZdr.Gate.Contracts.Wire.AttestReturnPC
import ProvableZdr.Gate.Contracts.Reply.SavedEntryIssue
import ProvableZdr.Gate.Contracts.SyscallSites.Pending
import ProvableZdr.Gate.Contracts.CallSetup.PhaseEntrySources
import ProvableZdr.Gate.Contracts.CallSetup.PendingFrame

namespace ProvableZdr.Gate.Contracts.Wire
open Spec Spec.Gate Proof Proof.CallSetup Contracts.Reply LinuxUser LinuxUserProofs

/-- A continuously saved call which returns to user mode on its first reply
remains the selected pending call throughout its saved interval. -/
private theorem saved_pending_before_return {pre t edges s w entry task}
    (path : DispatcherPath t edges s) (inv : Invariant installed (pre ++ edges) s w)
    (current : t.external.current = some pid1) (found : t.external.task? pid1 = some task)
    (phase : task.phase = .syscall entry) (continuous : ∀ e ∈ edges, SavedEntry e.after entry)
    (returns : ∀ {h s w answers u es}, Invariant installed h s w → s.external.current = some pid1 →
      s.external.task? pid1 = some task → Engine.step P s (.reply answers) = .next u es → Control.selected u) :
    s.external.current = some pid1 ∧ s.external.task? pid1 = some task ∧
      ∀ e ∈ edges, ∀ a, e.decision ≠ .reply a := by
  induction path generalizing pre with
  | nil => exact ⟨current,found,by simp⟩
  | @cons t d u es tail s step _ _ ih =>
    let e := Edge.mk t d u es
    obtain ⟨v,snap⟩ := inv.prefix pre.length e (by simp [e])
    have source : Invariant installed pre t v := by simpa [e] using snap
    have other : ∀ a, d ≠ .reply a := by
      rintro a rfl
      have active := returns source current found step
      obtain ⟨old,lookup,held | ⟨wait,held⟩⟩ := continuous e List.mem_cons_self
      all_goals
        change u.external.task? pid1 = some old at lookup
        have user := active.2
        simp [lookup,held,Task.Phase.isUser] at user
    obtain ⟨sel,lookup,_⟩ := pending_nonreply_frame current found phase other step
    obtain ⟨atLast,last,rest⟩ := ih (pre := pre ++ [e]) (by simpa [e] using inv) sel lookup
      (fun x mem => continuous _ (List.mem_cons_of_mem _ mem))
    exact ⟨atLast,last,fun x mem => (List.mem_cons.mp mem).elim (fun eq => eq ▸ other) (rest x)⟩

/-- Find the originating SYSCALL, recover the still-selected task, and
exclude every reply decision from the intervening history. -/
theorem attest_saved_interval (ioctl : Bool) (issued : SavedEntryIssue)
    (handler : ∀ {h s w u es answers}, Invariant installed h s w →
      ∀ p : KernelData.PendingSyscall s.external pid1, s.external.pendingSyscall? pid1 = some p →
      Engine.syscallNumber p.entry.context = (if ioctl then 16 else 318) →
      Engine.step P s (.reply answers) = .next u es → Control.selected u)
    {h s w entry} (inv : Invariant installed h s w) (mi : MachineInv s) (saved : SavedEntry s entry)
    (number : Engine.syscallNumber entry.context = (if ioctl then 16 else 318)) :
    ∃ pre issue delay task, h = pre ++ issue :: delay ∧ parentInstruction issue = some (if ioctl then 0x4000f6 else 0x400155) ∧
      (∀ e ∈ delay, ∀ a, e.decision ≠ .reply a) ∧ s.external.current = some pid1 ∧
      s.external.task? pid1 = some task ∧ task.phase = .syscall entry := by
  obtain ⟨pre,issue,delay,span⟩ := entry_interval inv.reached saved
  obtain ⟨v,snapshot⟩ := inv.prefix pre.length issue (by simp [span.split])
  have source : Invariant installed pre issue.before v := by simpa [span.split] using snapshot
  obtain ⟨pc,record,ret⟩ := issued inv span
  have measured : Coverage.MeasuredEntry entry := by
    obtain ⟨task,lookup,pending | ⟨wait,blocked⟩⟩ := saved
    · first | exact mi.pid1Ctx.pending lookup pending | simpa only [pending] using mi.pid1Ctx task lookup
    · first | exact mi.pid1Ctx.blocked lookup blocked | simpa only [blocked] using mi.pid1Ctx task lookup
  let site : SyscallSites.Site := if ioctl then .nsmIoctl else .getrandom
  have atPC : pc = BitVec.ofNat 64 site.row.syscall := by
    have back := attest_return_pc (nr := if ioctl then 16 else 318) measured
      (by rw [number]; cases ioctl <;> rfl) (by cases ioctl <;> simp)
    have sub := congrArg (fun p : BitVec 64 => p - 2) (ret.symm.trans back)
    simp only [BitVec.add_sub_cancel] at sub
    exact sub.trans (by unfold site; cases ioctl <;> decide +kernel)
  obtain ⟨i,dec,sel,rip⟩ := parentInstruction_source record
  obtain ⟨u,t,en,ran,current,found,phase,_⟩ :=
    SyscallSites.pending_entry site source.endpoint.refined.machine sel (rip.trans atPC) i
  have matchStep := Step.Result.next.inj ((show Engine.step P issue.before (.run i) = .next issue.after issue.events from dec ▸ span.step).symm.trans ran)
  have seen : u = issue.after := matchStep.1.symm
  subst u
  obtain ⟨other,otherAt,pending | ⟨why,suspend⟩⟩ := span.after
  · cases Option.some.inj (found.symm.trans otherAt)
    cases Task.Phase.syscall.inj (phase.symm.trans pending)
    have finalInv : Invariant installed ((pre ++ [issue]) ++ delay) s w := by simpa [span.split] using inv
    have path := (last_segment (e := issue) (span.split ▸ inv.reached)).2
    obtain ⟨cur,last,noReply⟩ := saved_pending_before_return path finalInv current found phase
      (fun x mem => (span.continuous x mem).2) (fun history selected holds step => by
        obtain ⟨p,hit,_,same⟩ := pendingSyscall?_of selected holds phase
        exact handler history p hit (same ▸ number) step)
    have loc : pc = (if ioctl then 0x4000f6 else 0x400155) := atPC.trans (by unfold site; cases ioctl <;> rfl)
    exact ⟨pre,issue,delay,t,span.split,record.trans (congrArg some loc),noReply,cur,last,phase⟩
  · cases Option.some.inj (found.symm.trans otherAt)
    rw [phase] at suspend
    contradiction

/-- Neither attestation wrapper can have a blocked entry when its first
reply always selects the parent again. The measured SYSCALL establishes
the initial pending task with the very entry preserved by the interval. -/
theorem attest_excludes_blocked (ioctl : Bool) (issued : SavedEntryIssue)
    (handler : ∀ {h s w u es answers}, Invariant installed h s w →
      ∀ p : KernelData.PendingSyscall s.external pid1, s.external.pendingSyscall? pid1 = some p →
      Engine.syscallNumber p.entry.context = (if ioctl then 16 else 318) →
      Engine.step P s (.reply answers) = .next u es → Control.selected u)
    {h s w task entry wait} (inv : Invariant installed h s w) (mi : MachineInv s)
    (lookup : s.external.task? pid1 = some task) (blocked : task.phase = .blocked entry wait)
    (number : Engine.syscallNumber entry.context = (if ioctl then 16 else 318)) : False := by
  have saved : SavedEntry s entry := ⟨task,lookup,.inr ⟨wait,blocked⟩⟩
  obtain ⟨_,_,_,t,_,_,_,_,present,phase⟩ := attest_saved_interval ioctl issued handler inv mi saved number
  cases Option.some.inj (lookup.symm.trans present)
  rw [phase] at blocked
  contradiction

/-- A blocked PID 1 cannot be resuming getrandom. Its measured issue installed
a selected pending call, every intervening non-reply preserves it and the first
reply ends the saved interval. -/
theorem draw_excludes_blocked (issued : SavedEntryIssue)
    (handler : ∀ {h s w u es answers}, Invariant installed h s w →
      ∀ p : KernelData.PendingSyscall s.external pid1, s.external.pendingSyscall? pid1 = some p →
      Engine.syscallNumber p.entry.context = 318 → Engine.step P s (.reply answers) = .next u es → Control.selected u)
    {h s w task entry wait} (inv : Invariant installed h s w) (mi : MachineInv s)
    (lookup : s.external.task? pid1 = some task) (blocked : task.phase = .blocked entry wait)
    (number : Engine.syscallNumber entry.context = 318) : False :=
  attest_excludes_blocked false issued handler inv mi lookup blocked number

end ProvableZdr.Gate.Contracts.Wire
