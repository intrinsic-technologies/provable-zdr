import ProvableZdr.Gate.Proof.Sub.ChildExec.FreshOutput
import ProvableZdr.Gate.Proof.Sub.ChildExec.UnwaitedRead
import ProvableZdr.Gate.Proof.Sub.ChildExec.UnwaitedWindow
import ProvableZdr.Gate.Proof.Sub.PhaseWindows.ChildOutcome
import ProvableZdr.Gate.Proof.Sub.ChildAssembly.EmitAttempts
import ProvableZdr.Gate.Proof.Sub.ChildReadEnds.ChildWaits

namespace ProvableZdr.Gate.Proof.Sub.ChildExec
open Spec Spec.Gate LinuxUser LinuxUserPrelude Contracts.Attempt Sub.ExecIsolation Sub.PhaseWindows
open Sub.ChildAssembly.EmitAttemptsProof Sub.Pid1OpenSites.Launch

private theorem noSinkRead {a : Monitor} {q : Attempt} {i : Nat} {e : Edge} {reader sink}
    (active : a.active = some i) (row : a.attempts[i]? = some q) (notWaited : q.waited = none)
    (valid : (observe installed a e).valid = true) : sinkRead? reader sink e = none := by
  cases seen : e.call with
  | none => simp [sinkRead?,seen]
  | some c =>
    simp [sinkRead?,seen,guard]
    intro who number _ _ f opened same _
    cases bytes : returnedBytes e c c.args.arg2 with
    | none => rfl
    | some bs =>
      obtain ⟨pipe,pipeIs⟩ : ∃ pipe, f.target = .pipe pipe := by
        cases kind : f.target <;> rw [kind] at same <;> first | exact ⟨_,rfl⟩ | contradiction
      rw [invalid_unwaited_read active row notWaited seen who number opened pipeIs
        (returned_count bytes) (Int.natCast_nonneg _)] at valid
      contradiction

/-- Every PID-1 sink read in an open attempt needs a successful wait in that
attempt. A task belonging to the same live child excludes all such reads. -/
theorem liveSinkReads {h s w tid task i q} (inv : Invariant installed h s w)
    (other : tid ≠ pid1) (found : s.external.task? tid = some task)
    (active : (monAt installed h).active = some i) (record : (monAt installed h).attempts[i]? = some q)
    (child : q.child = some tid) (reader : OpenFileId) (sink : PipeId) :
    ∀ e ∈ attemptEdges (history h) q, sinkRead? reader sink e = none := by
  intro e mem
  obtain ⟨k,atK⟩ := List.getElem?_of_mem mem
  let j := q.beginAt + 1 + k
  have lookup : h[j]? = some e := (attemptEdges_get atK).2
  have bound : j < h.length := (List.getElem?_eq_some_iff.mp lookup).1
  have quiet : ∀ n < h.length, Launch.Send82Quiet (monAt installed (h.take n)) :=
    fun n hn => Launch.send82Quiet_of_invariant inv n (Nat.le_of_lt hn)
  have open_ := ((Launch.strictWindowInv_monAt installed h quiet).win.open_iff _ _ record).2 active
  obtain ⟨on,prior,saved,_⟩ := (Launch.attempt_birth_and_active installed h inv.endpoint.monitor quiet record).2.2.2
    j (by dsimp [j]; omega) (Nat.le_of_lt bound) (by simp [open_])
  obtain ⟨_,_,_,⟨_,after⟩,_⟩ := edge_facts inv lookup
  have valid := after.endpoint.monitor
  rw [Sub.Pid1OpenSites.Launch.monAt_snoc] at valid
  exact noSinkRead on saved (unwaitedWindow inv other found active record child (by dsimp [j]; omega)
    (Nat.le_of_lt bound) saved) valid

end ProvableZdr.Gate.Proof.Sub.ChildExec
