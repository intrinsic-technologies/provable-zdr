import ProvableZdr.Gate.Contracts.Launch.StatusCut
import ProvableZdr.Gate.Contracts.Reply.EdgeCut
import ProvableZdr.Gate.Proof.Sub.KfProvenance.StatusRead

namespace ProvableZdr.Gate.Proof.Sub.KfProvenance
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls

/-- Locate the recorded marker at the source of the actual read. The handler starts
on PID 1's space and completion preserves the memory produced by the read. -/
theorem marker_at_read {pre suffix tail : List Edge} {fork e : Edge} {s w c id byte} {j : Nat}
    (inv : Invariant installed (pre ++ fork :: (suffix ++ tail)) s w)
    (atRead : suffix[j]? = some e) (parent : c.tid = pid1) (one : c.result = some 1)
    (recorded : returnedBytes e c c.args.arg2 = some (octets [byte]))
    {start : Context} {last : KernelData} {task : Task} {len : Nat}
    (copy : StatusCopy start last id c.args.arg2 len)
    (pipes : start.kernel.pipe? id = e.before.external.pipe? id)
    (current : start.kernel.currentTask? = some task) (zero : task.space = ⟨0⟩)
    (spaces : e.after.external.spaces = last.spaces)
    (backing : e.after.external.backing = last.backing) :
    ∃ upto p, upto ≤ suffix.length ∧
      (MarkerHistory.stateAt fork.after suffix upto).external.pipe? id = some p ∧
      p.peek 1 = [byte] := by
  obtain ⟨p, n, sc, found, positive, scatter, scSpaces, scBacking⟩ := copy
  obtain ⟨bound, row⟩ := List.getElem?_eq_some_iff.mp atRead
  have drop := List.drop_eq_getElem_cons bound
  rw [row] at drop
  obtain ⟨_, after⟩ := Contracts.Reply.after_edge inv
    (pre := pre ++ fork :: suffix.take j) (e := e) (post := suffix.drop (j+1) ++ tail) (by
      conv => lhs; rw [← List.take_append_drop j suffix, drop]
      simp)
  obtain ⟨t, atTask, _⟩ := after.endpoint.pid1Process.task
  have tSpace := after.endpoint.refined.machine.images.taskSpace t atTask
  refine ⟨j, p, Nat.le_of_lt bound, ?_, ?_⟩
  · rw [(MarkerHistory.stateAt_read (CallSetup.last_segment inv.reached).2 atRead).1, ← pipes]
    exact found
  · exact marker_of_scatter parent one recorded positive scatter current atTask (tSpace.trans zero.symm)
      zero after.endpoint.refined.machine.backingPages (spaces.trans scSpaces) (backing.trans scBacking)

end ProvableZdr.Gate.Proof.Sub.KfProvenance
