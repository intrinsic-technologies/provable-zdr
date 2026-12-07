import ProvableZdr.Gate.Contracts.Reply.MeasuredWrite
import ProvableZdr.Gate.Contracts.Wire.ReadyPath
import ProvableZdr.Gate.Contracts.CallSetup.PhaseEntrySources

namespace ProvableZdr.Gate.Contracts.Wire
open Spec Spec.Gate Proof LinuxUser LinuxUserProofs Proof.CallSetup Contracts.Reply

private theorem mem_drop_at {h : List Edge} {lo i : Nat} {edge : Edge}
    (le : lo ≤ i) (atIndex : h[i]? = some edge) : edge ∈ h.drop lo := by
  apply List.mem_of_getElem? (i := i-lo)
  rw [List.getElem?_drop,show lo+(i-lo) = i by omega]
  exact atIndex

/-- A recorded SYSCALL that introduces the still-saved write entry occurs
strictly after the reservation's wire CALL. The intervening lifetime of an
older entry would contradict the user-mode CALL at its own history index. -/
theorem write_issue_since_call {h s w pre issued entry sysPre issue delay}
    (inv : Invariant installed h s w) (origin : LastWireCall h pre issued installed.vsock)
    (caller : issued.before.RIP.toNat ∈ ReleasePC.frameWrites)
    (span : EntryInterval h entry sysPre issue delay) (record : parentInstruction issue = some writePrelude.issue) :
    ∃ z ∈ h.drop (pre.length+1), wireSyscallEntry issued z = true := by
  obtain ⟨tail,split,user,_⟩ := origin
  have atCall : h[pre.length]? = some issued := by rw [split]; simp
  have atSys : h[sysPre.length]? = some issue := by rw [span.split]; simp
  obtain ⟨input,decision,active,ip⟩ := parentInstruction_source record
  have later : pre.length < sysPre.length := by
    apply Classical.byContradiction
    intro missing
    by_cases same : pre.length = sysPre.length
    · rw [same,atSys] at atCall
      cases Option.some.inj atCall
      rw [ip] at caller
      exact (by decide +kernel : writePrelude.issue.toNat ∉ ReleasePC.frameWrites) caller
    · have inside := mem_drop_at (lo := sysPre.length+1) (by omega) atCall
      have belongs : issued ∈ delay := by simpa [span.split,List.drop_length_add_append] using inside
      obtain ⟨task,found,pending | ⟨_,blocked⟩⟩ := (span.continuous issued belongs).1
      · have selected := user.2
        simp [found,pending,Task.Phase.isUser] at selected
      · have selected := user.2
        simp [found,blocked,Task.Phase.isUser] at selected
  refine ⟨issue,mem_drop_at later atSys,?_⟩
  obtain ⟨cursor,source⟩ := inv.prefix sysPre.length issue atSys
  have before : Invariant installed sysPre issue.before cursor := by simpa [span.split] using source
  obtain ⟨task,_,run⟩ := wire_syscall_entry before active (.inr ip) input
  have step := span.step
  rw [decision] at step
  have actual := (Step.Result.next.inj (step.symm.trans run)).1
  simp [wireSyscallEntry,decision,active.1,active.2,caller,ip,actual,Syscall.pending,task?_setTask,
    Task.Phase.syscallEntry?]
  rfl

end ProvableZdr.Gate.Contracts.Wire
