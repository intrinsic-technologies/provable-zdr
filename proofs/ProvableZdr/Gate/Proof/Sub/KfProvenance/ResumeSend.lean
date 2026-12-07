import ProvableZdr.Gate.Proof.Machine.CallPolicyWrites

namespace ProvableZdr.Gate.Proof.Sub.KfProvenance
open Spec Spec.Gate LinuxUser LinuxUserPrelude

/-- The open file retained by a valid VSOCK send wait has a socket target. -/
theorem sendTarget_of_valid {s u : KernelState} {tid answers es c task entry it f}
    (valid : s.external.socketWaitsValid = true) (found : s.external.task? tid = some task)
    (blocked : task.phase = .blocked entry (.socket (.vsock (.send it))))
    (opened : (Edge.mk s (.resume tid answers) u es).callFile c = some f) :
    CallPolicy.WriteTarget c.tid f.target := by
  have held : s.external.openFiles.openFiles.get? it.file = some f := by
    simpa [Edge.callFile, found, Task.heldWait, blocked, Wait.references, SocketWait.references] using opened
  have row := List.all_eq_true.mp valid (tid, task)
    (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr found)
  simp only [Task.heldWait, blocked, SocketTable.socketWaitValid] at row
  obtain ⟨sock, hit, _⟩ := (Option.any_eq_true _ _).mp (Bool.and_eq_true_iff.mp row).2
  unfold SocketTable.waitSocket? at hit
  obtain ⟨openedFile, fileAt, rest⟩ := Option.bind_eq_some_iff.mp hit
  cases Option.some.inj (held.symm.trans fileAt)
  obtain ⟨_, _, rest⟩ := Option.bind_eq_some_iff.mp rest
  cases kind : f.target <;> rw [kind] at rest <;> first | contradiction | simp [CallPolicy.WriteTarget]

end ProvableZdr.Gate.Proof.Sub.KfProvenance
