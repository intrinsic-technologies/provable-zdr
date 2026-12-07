import ProvableZdr.Gate.Contracts.Receive.AttestPendingMemory
import ProvableZdr.Gate.Contracts.Wire.AttestEntry

namespace ProvableZdr.Gate.Proof.Receive
open Spec Spec.Gate LinuxUser LinuxUserProofs CallSetup
open ProvableZdr.Gate.Contracts.Wire

/-- The issuing 0F 05 and the pending decisions together retain every byte
of the raw header and request body set up by the calling dispatcher. -/
theorem attest_ioctl_issue_memory {h s i u es delay r w}
    (inv : Invariant installed (h ++ ⟨s,.run i,u,es⟩ :: delay) r w)
    (live : Control.selected s) (pc : s.RIP = 0x4000f6)
    (wait : ∀ e ∈ delay, ∀ a, e.decision ≠ .reply a) :
    (r.external.task? pid1).map Task.space = (s.external.task? pid1).map Task.space ∧
    r.external.spaces = s.external.spaces ∧ r.external.backing = s.external.backing ∧
    ∀ base count, AttestUnwritten base count h s (h ++ ⟨s,.run i,u,es⟩ :: delay) r := by
  let issue : Edge := ⟨s,.run i,u,es⟩
  obtain ⟨v,snap⟩ := inv.prefix h.length issue (by simp [issue])
  have before : Invariant installed h s v := by simpa [issue] using snap
  obtain ⟨task,found,ran⟩ := attestation_syscall_entry before live pc i
  obtain ⟨issued,path⟩ := last_segment (e := issue) inv.reached
  have matchStep := Step.Result.next.inj (issued.symm.trans ran)
  have after : u = Syscall.pending s pid1 task i.bits := matchStep.1
  let entry := Syscall.entryOf (attemptState s i.bits)
  let pending := {task with phase := Task.Phase.syscall entry}
  have cur : u.external.current = some pid1 := by rw [after]; exact live.1
  have next : u.external.task? pid1 = some pending := by simp [after,Syscall.pending,pending,entry,Syscall.entryOf,task?_setTask]
  obtain ⟨taskAt,spaces,back,unwritten⟩ := attest_pending_memory path cur next (show pending.phase = .syscall entry from rfl) wait
  refine ⟨by rw [taskAt,found]; rfl,spaces.trans (by change u.external.spaces = _; rw [after]; rfl),
    back.trans (by change u.external.backing = _; rw [after]; rfl),?_⟩
  intro base count
  have start : AttestUnwritten base count h s (h ++ [issue]) u :=
    .tables rfl (by change (u.external.task? pid1).map Task.space = _; rw [next,found]; rfl)
      (by change u.external.spaces = _; rw [after]; rfl)
      (by change u.external.backing = _; rw [after]; rfl)
  simpa [issue] using start.append (unwritten (h ++ [issue]) base count)

/-- The request and raw header survive the original instruction and all
accepted decisions up to its pending reply. -/
theorem attest_ioctl_unwritten_to_reply {h s i u es delay r w}
    (inv : Invariant installed (h ++ ⟨s,.run i,u,es⟩ :: delay) r w)
    (live : Control.selected s) (pc : s.RIP = 0x4000f6)
    (wait : ∀ e ∈ delay, ∀ a, e.decision ≠ .reply a) (base count : Nat) :
    AttestUnwritten base count h s (h ++ ⟨s,.run i,u,es⟩ :: delay) r :=
  (attest_ioctl_issue_memory inv live pc wait).2.2.2 base count

end ProvableZdr.Gate.Proof.Receive
