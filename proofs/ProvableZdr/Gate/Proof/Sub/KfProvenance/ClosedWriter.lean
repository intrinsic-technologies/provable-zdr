import ProvableZdr.Gate.Proof.Sub.KfProvenance.WriterHistory
import ProvableZdr.Gate.Proof.Sub.KfProvenance.BeforePipes
import ProvableZdr.Gate.Proof.Launch.AttemptStepHistory
import ProvableZdr.Gate.Proof.Sub.ReadParts.ProtocolAttempts

namespace ProvableZdr.Gate.Proof.Sub.KfProvenance
open Spec Spec.Gate LinuxUser

/-- Once the active attempt has closed its input, the kernel cannot restore its writer. -/
theorem closed_input_has_no_writer (sources : ∀ {h s w}, Invariant installed h s w → SourceFacts h s)
    {h s w} {i : Nat} {q : Attempt} {p : PipeId} (inv : Invariant installed h s w)
    (active : (monAt installed h).active = some i) (row : (monAt installed h).attempts[i]? = some q)
    (first : q.pipes[0]? = some p) (closed : q.inputClosed = true) : s.external.pipeHasWriter p = false := by
  cases had : s.external.pipeHasWriter p with
  | false => rfl
  | true =>
    obtain ⟨k,old,c,n,e,_,which,begin_,atK,seen,who,nr,_,_,_,later,atN,_,prepared,_⟩ :=
      restoration_window inv (sources inv) row first closed had
    obtain ⟨_,arch⟩ := inv.prefix n e atN
    obtain ⟨ref,_,number,_⟩ := prepared.call
    have clean := pending_pipe_before_close @sources arch ref number
    have before : (h.take n)[k]? = some old := (List.getElem?_take_of_lt later).trans atK
    obtain ⟨j,kj,jn,off⟩ := clean k old c before seen who nr
    have bound := (List.getElem?_eq_some_iff.mp atN).1
    have le : j ≤ n := by simpa [List.length_take,Nat.min_eq_left (Nat.le_of_lt bound)] using jn
    rw [List.take_take,Nat.min_eq_left le] at off
    have finish := ((ReadParts.strictWindow_of_invariant inv).win.open_iff i q row).2 active
    have window := (Launch.attempt_birth_and_active installed h inv.endpoint.monitor
      (fun n lt => Launch.send82Quiet_of_invariant inv n (Nat.le_of_lt lt)) row).2.2.2 j (by omega)
      (by omega) (by rw [finish]; simp)
    have clash := off.symm.trans window.1
    cases clash

end ProvableZdr.Gate.Proof.Sub.KfProvenance
