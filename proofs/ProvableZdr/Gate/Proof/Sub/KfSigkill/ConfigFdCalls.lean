import ProvableZdr.Gate.Proof.Sub.KfSigkill.ConfigFdRow
import ProvableZdr.Gate.Proof.Sub.KfSigkill.SavedCopies
import ProvableZdr.Gate.Proof.Sub.Pid1Stack.CryptoPlacementParts

namespace ProvableZdr.Gate.Proof.KfSigkill.ConfigFd
open Spec Spec.Gate LinuxUser LinuxUser.Machine CallSetup Sub.Kept Sub.Pid1Stack.ClaimsJCopy

private def missesFdWord (pc : Nat) : Bool := Id.run do
  let some obj := outputObject pc | return false
  let some start := objStart obj | return false
  return decide (start + obj.capacity ≤ 0x44e010 ∨ 0x44e018 ≤ start)

private theorem object_bounds : ReleasePC.cryptoCalls.all (fun entry => missesFdWord entry.1) = true := by
  decide +kernel

/-- The output of every measured crypto CALL misses the session descriptor in CONFIG. -/
theorem crypto_misses {h w im e ret} (inv : Invariant installed h e.before w) (parts : Parts h e.before)
    (past : ∀ {pre x tail}, h = pre ++ x :: tail → Parts pre x.before)
    (transfers : PriorTransfers h) (call : CryptoCall im e ret) : ∀ a, row.Q a →
    ¬ CryptoBridge.inRange (im.output e.after) a := by
  have place : OutputInObject h e.before e.after im := by
    by_cases scalar : e.before.RIP = 0x401547
    · obtain ⟨s,d,u,es⟩ := e
      obtain ⟨i, hd, _⟩ := call.run
      change d = .run i at hd
      subst d
      exact placement_401547 inv call scalar
    · exact placement_of_parts inv parts past transfers call scalar
  have checked := List.all_eq_true.mp object_bounds _ call.call
  change missesFdWord e.before.RIP.toNat = true at checked
  cases found : outputObject e.before.RIP.toNat with
  | none => simp [missesFdWord, found] at checked
  | some obj =>
    cases startEq : objStart obj with
    | none => simp [missesFdWord, found, startEq] at checked
    | some start =>
      have apart : start + obj.capacity ≤ 0x44e010 ∨ 0x44e018 ≤ start := by
        simpa [missesFdWord, found, startEq] using checked
      obtain ⟨base,atBase,bounds⟩ := place obj found
      have eq := objStart_at startEq atBase
      rintro a ⟨p,mem,lo,hi⟩ inside
      obtain rfl : p = (0x44e010,0x44e018) := List.mem_singleton.mp mem
      obtain ⟨left,right⟩ := bounds _ inside
      change 0x44e010 ≤ a at lo
      change a < 0x44e018 at hi
      omega

/-- Bounds on the writes of the PID-1 syscall whose issuing context is live on the row. -/
def SavedCopyBounds : Prop :=
  ∀ {h s w}, Invariant installed h s w → Parts h s →
    (∀ {pre x tail}, h = pre ++ x :: tail → Parts pre x.before) →
    ∀ {task entry}, s.external.task? pid1 = some task → (task.phase = .syscall entry ∨ ∃ wait, task.phase = .blocked entry wait) →
    (∃ p ∈ row.live, onSpan h (Pid1Prov.savedIssueContext entry) p) →
    AvoidRel.SyscallWriteDisjoint row.Q s.external (Engine.syscallNumber entry.context)
      (Engine.syscallArguments entry.context)

theorem saved_of_issue (issue : SavedCopies.IssueBounds row.Q) : SavedCopyBounds := by
  intro h s w inv parts past task entry found carried _
  have bounds := SavedCopies.qWrites issue inv parts past
  rcases carried with pending | ⟨wait, blocked⟩
  · exact bounds.pending task entry found pending
  · exact bounds.blocked task entry wait found blocked

/-- A blocked retry uses the saved syscall arguments. Crypto outputs use their measured objects. -/
theorem calls_of_saved (copies : SavedCopyBounds)
    (transfers : ∀ {h s w}, Invariant installed h s w →
      (∀ e ∈ h, MachineInv e.before) → PriorTransfers h) (p : Span) (mem : p ∈ row.live) :
    CallMissesP row p where
  pending inv parts past call on := by
    obtain ⟨_,found,phase⟩ := pendingSyscall_lookup call
    exact copies inv parts past found (.inl phase) ⟨p, mem, on⟩
  blocked inv parts past task entry wait found phase on :=
    (parts.stop.pid1WaitArgs found phase).writeDisjoint
      (copies inv parts past found (.inr ⟨wait,phase⟩) ⟨p, mem, on⟩)
  crypto inv parts past call _ := by
    apply crypto_misses inv parts past _ call
    apply transfers inv
    intro e member
    obtain ⟨pre,tail,cut⟩ := List.append_of_mem member
    exact (past cut).machine

end ProvableZdr.Gate.Proof.KfSigkill.ConfigFd
