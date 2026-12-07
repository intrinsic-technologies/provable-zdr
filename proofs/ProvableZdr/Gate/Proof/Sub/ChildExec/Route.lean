import ProvableZdr.Gate.Proof.Machine.Extra.ChildMarkerRoute
import ProvableZdr.Gate.Contracts.Launch.MarkerControl

/-!
# Reporter continuation after the child's marker write

`MarkerHistory.ReporterContinuation` lowers every edge after a successful
one-byte status write to a block history from the reporter block. When none of
those edges commits an exec, every edge is a `stay` step, so the lowering is
the physical exclusion of a later exec (`marked_suffix_excludes_exec`).
-/

namespace ProvableZdr.Gate.Proof.Sub.ChildExec
open Spec Spec.Gate LinuxUser

/-- With no exec of `tid`, every edge stays at the current block. -/
theorem blockHistory_of_no_exec {tid : Tid} {pc : Nat} :
    ∀ {edges : List Edge}, (∀ e ∈ edges, executed e tid = false) →
      MarkerHistory.BlockHistory tid pc edges
  | [], _ => .nil pc
  | e :: tail, no =>
    .cons (fun hit => by rw [no e List.mem_cons_self] at hit; cases hit) (.stay pc)
      (blockHistory_of_no_exec (fun x mem => no x (List.mem_cons_of_mem e mem)))

/-- A completed write call is not the caller's successful exec. -/
theorem write_not_executed {e : Edge} {c : Call} {tid : Tid} (mi : MachineInv e.before)
    (call : e.call = some c) (who : c.tid = tid) (nr : c.nr = 1) : executed e tid = false := by
  cases hit : executed e tid with
  | false => rfl
  | true =>
    obtain ⟨answers, d⟩ := Quiet.executed_reply hit
    obtain ⟨ref', pending', cnr, _, _⟩ := Contracts.Attempt.call_reply d call
    obtain ⟨s, dd, u, es⟩ := e
    change dd = .reply answers at d
    subst d
    obtain ⟨ref, pending, nr59, _, _⟩ := Extra.ChildTrack.pending_at_exec mi hit
    subst who
    cases pending.symm.trans pending'
    rw [nr59] at cnr
    rw [nr] at cnr
    cases cnr

/-- The successful one-byte status write of the child is its recorded marker. -/
theorem marker_record {write : Edge} {c : Call} {file : OpenFile} {tid : Tid} {status : PipeId}
    (mi : MachineInv write.before) (call : write.call = some c) (who : c.tid = tid) (nr : c.nr = 1)
    (size : c.args.arg3 = 1) (opened : write.callFile c = some file) (target : file.target = .pipe status)
    (one : c.result = some 1) :
    Contracts.Attempt.preExecObservation tid status write = some .markerWritten := by
  have quiet := write_not_executed mi call who nr
  have test : (OpenTarget.pipe status == OpenTarget.pipe status) = true := by
    change (status == status) = true
    exact beq_iff_eq.mpr rfl
  simp [Contracts.Attempt.preExecObservation, quiet, call, who, nr, size, opened, target, one, guard, test]

/-- The reporter continuation over the attempt suffix after the child's fork:
the walk from the concrete marker write excludes every later exec. -/
theorem reporter_continuation {front suffix rest : List Edge} {fork : Edge} {last w tid status}
    (inv : Invariant installed (front ++ fork :: (suffix ++ rest)) last w)
    (track : ∀ {h s v}, Invariant installed h s v → Extra.ChildTrack Extra.ChildTrack.rules h s)
    (machine : ∀ {h s v}, Invariant installed h s v → MachineInv s) (other : tid ≠ pid1)
    (noFork : ∀ x ∈ suffix, ∀ c n, x.call = some c → c.tid = pid1 → c.nr = 57 → c.result = some n → False)
    (inside : ∀ k x, suffix[k]? = some x → Contracts.Attempt.preExecObservation tid status x = some .markerWritten →
      ¬ MarkerHistory.outsideReporter (MarkerHistory.stateAt fork.after suffix k) tid) :
    MarkerHistory.ReporterContinuation tid status suffix := by
  intro pre write post cut c file call who nr size opened target one
  have member : write ∈ front ++ fork :: (suffix ++ rest) := by simp [cut]
  obtain ⟨v, atWrite⟩ := inv.prefix ((front ++ [fork]) ++ pre).length write (by
    simp [cut, List.append_assoc])
  have record := marker_record (machine atWrite) call who nr size opened target one
  exact blockHistory_of_no_exec
    (Extra.ChildTrack.marked_suffix_excludes_exec inv track machine other noFork inside cut record)

end ProvableZdr.Gate.Proof.Sub.ChildExec
