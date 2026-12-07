import ProvableZdr.Gate.Contracts.Cleanup.RetryHistory
import ProvableZdr.Gate.Contracts.Cleanup.Path
import ProvableZdr.Gate.Contracts.Cleanup.FlagBranch
import ProvableZdr.Gate.Contracts.Cleanup.ChildFlag
import ProvableZdr.Gate.Contracts.CallSetup.SlotStores
import ProvableZdr.Gate.Proof.Network

namespace ProvableZdr.Gate.Proof.Cleanup
open Spec Spec.Gate LinuxUser LinuxUserProofs

private theorem channels_only_pid1 {ops : List (Option Tid × SocketOp)}
    (valid : (channels ops).valid = true) : ∀ x ∈ ops, x.1 = some pid1 := by
  unfold channels at valid
  generalize start : ({} : Channels) = init at valid
  clear start
  suffices init.valid = true ∧ ∀ x ∈ ops, x.1 = some pid1 from this.2
  induction ops generalizing init with
  | nil => exact ⟨valid,by simp⟩
  | cons x xs ih =>
    simp only [List.foldl_cons] at valid
    obtain ⟨head,tail⟩ := ih _ valid
    suffices init.valid = true ∧ x.1 = some pid1 from
      ⟨this.1,fun y hy => (List.mem_cons.mp hy).elim (fun eq => eq ▸ this.2) (tail y)⟩
    clear ih valid tail
    rcases x with ⟨t,op⟩
    constructor
    · cases op <;> dsimp only at head <;> repeat' first | exact head | contradiction | split at head
    · change t = some pid1
      apply Classical.byContradiction
      intro ne
      cases op <;> simp [ne] at head

/-- The valid channel history rules out any archived transport output whose
actor was not PID 1. This includes network turns even when the kernel model
could emit a TCP shutdown on another trace. -/
theorem archived_peer_no_output {h s w e} (inv : Invariant installed h s w) (member : e ∈ h)
    (peer : e.actor ≠ some pid1) : e.events.filterMap installed.vsock.output = [] := by
  cases outputs : e.events.filterMap installed.vsock.output with
  | nil => rfl
  | cons op tail =>
    apply False.elim
    apply peer
    apply channels_only_pid1 inv.endpoint.channels.channel (e.actor,op)
    apply List.mem_flatMap.mpr
    refine ⟨e,member,List.mem_map.mpr ⟨op,?_,rfl⟩⟩
    rw [outputs]; exact List.mem_cons_self

end ProvableZdr.Gate.Proof.Cleanup
