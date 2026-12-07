import ProvableZdr.Gate.Contracts.Reply.SavedEntryIssue
import ProvableZdr.Gate.Contracts.Coverage.StackOwn
import ProvableZdr.Gate.Census.LiveCryptoDF

namespace ProvableZdr.Gate.Proof.Pid1Prov
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs CallSetup Census
open ProvableZdr.Gate.Contracts.Reply

private theorem not_selected_of_saved {s entry} (saved : SavedEntry s entry) :
    ¬ Control.selected s := by
  rintro ⟨_, user⟩
  obtain ⟨task, found, pending | ⟨wait, blocked⟩⟩ := saved
  · simp [found, pending, Task.Phase.isUser] at user
  · simp [found, blocked, Task.Phase.isUser] at user

/-- A read's saved entry still refers to the caller at the actual SYSCALL.
No selected PID-1 instruction runs while that same entry remains saved. -/
theorem readSavedOrigin {h s w entry} (inv : Invariant installed h s w)
    (machines : ∀ e ∈ h, MachineInv e.before) (saved : SavedEntry s entry)
    (ret : entry.returnPoint.rip = 0x4000d0) :
    ∃ pre issue rest v, h = pre ++ issue :: rest ∧ Invariant installed pre issue.before v ∧
      Control.selected issue.before ∧ issue.before.RIP = 0x4000ce ∧
      callStack pre = callStack h ∧
      Engine.syscallArguments entry.context = Engine.syscallArguments (ThreadContext.capture issue.before) ∧
      Engine.syscallNumber entry.context = Engine.syscallNumber (ThreadContext.capture issue.before) := by
  obtain ⟨pre, issue, rest, span⟩ := entry_interval inv.reached saved
  have member : issue ∈ h := by rw [span.split]; simp
  obtain ⟨v, source⟩ := inv.prefix pre.length issue (by simp [span.split])
  have earlier : Invariant installed pre issue.before v := by simpa [span.split] using source
  obtain ⟨pc, ran, next⟩ := span.issuedSaved earlier (machines issue member)
  obtain ⟨i, decision, active, atPC⟩ := parentInstruction_source ran
  have ip : issue.before.RIP = 0x4000ce := by
    rw [ret, ← atPC] at next
    have offset := congrArg (fun p : BitVec 64 => p - 2) next.symm
    rw [show (0x4000d0 : BitVec 64) - 2 = 0x4000ce by decide,
      BitVec.add_sub_cancel] at offset
    exact offset
  have step := span.step
  rw [decision] at step
  obtain ⟨task, installedEntry, found, phase, issued, _⟩ :=
    Census.stepSpec_of_syscall (pc := 0x4000ce) (by decide) earlier active ip step
  have same : installedEntry = entry := by
    obtain ⟨old, lookup, pending | ⟨wait, blocked⟩⟩ := span.after
    · have eq := Option.some.inj (found.symm.trans lookup)
      exact Task.Phase.syscall.inj (phase.symm.trans (eq ▸ pending))
    · have eq := Option.some.inj (found.symm.trans lookup)
      have impossible : Task.Phase.syscall installedEntry = .blocked entry wait :=
        phase.symm.trans (eq ▸ blocked)
      cases impossible
  have keepIssue : stackChange issue = .keep :=
    stackChange_of_keepPC (by rw [ip]; decide +kernel)
  have keepRest : ∀ e ∈ rest, stackChange e = .keep := by
    intro e mem
    apply Coverage.stackChange_of_peer
    cases eq : parentInstruction e with
    | none => rfl
    | some p =>
      obtain ⟨_, _, sel, _⟩ := parentInstruction_source eq
      obtain ⟨held, _⟩ := span.continuous e mem
      exact (not_selected_of_saved held sel).elim
  have frames : callStack pre = callStack h := by
    have cut : h = (pre ++ [issue]) ++ rest := by simp [span.split]
    rw [cut,
      (privconst% ProvableZdr.Gate.Census.LiveCryptoDF
        ProvableZdr.Gate.Proof.Census.LiveCryptoDF.callStack_append_keep) _ _ keepRest,
      callStack_snoc, keepIssue]
    rfl
  refine ⟨pre, issue, rest, v, span.split, earlier, active, ip, frames, same ▸ issued.arguments, ?_⟩
  rw [← same]
  change ((installedEntry.context.get .rax).setWidth 32).setWidth 64 =
    (((ThreadContext.capture issue.before).get .rax).setWidth 32).setWidth 64
  rw [issued.rax]
  rfl

end ProvableZdr.Gate.Proof.Pid1Prov
