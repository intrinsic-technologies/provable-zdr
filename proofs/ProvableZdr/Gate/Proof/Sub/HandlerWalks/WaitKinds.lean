import ProvableZdr.Gate.Proof.Sub.HandlerWalks.WaitKindsCore
import ProvableZdr.Gate.Proof.Sub.HandlerWalks.ReadIterator
import ProvableZdr.Gate.Proof.Machine.Extra.RetryNormal

namespace ProvableZdr.Gate.Proof.Sub.HandlerWalks
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open Contracts Pid1OpenSites.Launch

/-- Follow a continuously blocked PID-1 entry to its first reply and its own retries. -/
theorem blocked_induction {number : BitVec 64} {property : Wait → Prop}
    (machine : ∀ {h s w}, Invariant installed h s w → MachineInv s) (hidden : ChildStepHiddenParentFrame)
    (issued : ∀ {h s w a u es t entry wait}, Invariant installed h s w → MachineInv s →
      s.external.current = some pid1 → Engine.step P s (.reply a) = .next u es → u.external.task? pid1 = some t →
      t.phase = .blocked entry wait → Engine.syscallNumber entry.context = number → property wait)
    (retried : ∀ {h s w a u es t entry wait}, Invariant installed h s w → MachineInv s →
      Engine.step P s (.resume pid1 a) = .next u es → u.external.task? pid1 = some t →
      t.phase = .blocked entry wait →
      (∀ {old reason}, s.external.task? pid1 = some old → old.phase = .blocked entry reason → property reason) →
      property wait)
    {h s w t entry wait} (inv : Invariant installed h s w) (found : s.external.task? pid1 = some t)
    (phase : t.phase = .blocked entry wait) (nr : Engine.syscallNumber entry.context = number) : property wait :=
  blocked_induction_when (BlockedQ.ofInv @machine hidden)
    (fun _ inv mi sel st hit ph nr => issued inv mi sel st hit ph nr)
    (fun _ inv mi st hit ph prior => retried inv mi st hit ph @prior)
    inv ⟨w, inv⟩ found phase nr

namespace RetryFamily

/-- The initial handler fixes the wait family. A child wait reblocks with the same reason;
an accepted timer retry cannot reblock. -/
theorem of_history (kind : RetryFamily)
    (machine : ∀ {h s w}, Invariant installed h s w → MachineInv s)
    (hidden : ChildStepHiddenParentFrame) {h s w t entry wait} (inv : Invariant installed h s w)
    (found : s.external.task? pid1 = some t) (phase : t.phase = .blocked entry wait)
    (nr : Engine.syscallNumber entry.context = kind.number) : kind.holds wait :=
  blocked_induction @machine hidden (fun inv mi sel st hit ph nr => kind.on_reply inv mi sel st hit ph nr)
    (fun inv mi st hit ph prior => kind.on_retry inv mi st hit ph @prior) inv found phase nr

end RetryFamily

theorem wait4_retry_reason {h s w t en wait} (machine : ∀ {h s w}, Invariant installed h s w → MachineInv s)
    (hidden : ChildStepHiddenParentFrame) (inv : Invariant installed h s w)
    (found : s.external.task? pid1 = some t) (phase : t.phase = .blocked en wait)
    (nr : (Engine.syscallNumber en.context).toNat = 61) :
    ∃ target addr usage, wait = .child target addr usage := by
  have shape := RetryFamily.of_history .wait4 @machine hidden inv found phase (BitVec.eq_of_toNat_eq nr)
  cases wait <;> first | exact ⟨_,_,_,rfl⟩ | cases shape

theorem sleep_retry_reason {h s w t en wait} (machine : ∀ {h s w}, Invariant installed h s w → MachineInv s)
    (hidden : ChildStepHiddenParentFrame) (inv : Invariant installed h s w)
    (found : s.external.task? pid1 = some t) (phase : t.phase = .blocked en wait)
    (nr : (Engine.syscallNumber en.context).toNat = 230) :
    ∃ timer, wait = .sleep timer := by
  have shape := RetryFamily.of_history .sleep @machine hidden inv found phase (BitVec.eq_of_toNat_eq nr)
  cases wait <;> first | exact ⟨_,rfl⟩ | cases shape

end ProvableZdr.Gate.Proof.Sub.HandlerWalks
