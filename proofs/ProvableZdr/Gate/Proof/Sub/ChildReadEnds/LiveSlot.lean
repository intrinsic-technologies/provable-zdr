import ProvableZdr.Gate.Proof.Sub.ChildReadEnds.CleanupTest
import ProvableZdr.Gate.Proof.Sub.MTruncate.SlotMain
import ProvableZdr.Gate.Proof.Sub.MTruncate.WaitTerminal

namespace ProvableZdr.Gate.Proof.Sub.ChildReadEnds
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserPrelude LinuxUserProofs X86 X86Proofs Kept

/-- A failed wait on the tracked PID removes its task. The monitor then
prevents a later fork, so the PID cannot have been reused at this cut. -/
theorem slotLive_of_task {h s w tid t} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (out : outstandingChild h = some tid) (has : s.external.task? tid = some t) :
    MTruncate.Live h tid := by
  refine ⟨out, ?_⟩
  rintro ⟨m, x, c, n, get, seen, who, nr, result, neg, arg⟩
  have quiet : ∀ y ∈ h.drop m, ∀ c' n', y.call = some c' → c'.tid = pid1 → c'.nr = 57 →
      c'.result = some n' → False := by
    intro y mem c' n' call who' nr' result'
    obtain ⟨j, idx⟩ := List.getElem?_of_mem mem
    rw [List.getElem?_drop] at idx
    rcases Nat.eq_zero_or_pos j with rfl | pos
    · rw [Nat.add_zero, get] at idx
      cases idx
      cases Option.some.inj (seen.symm.trans call)
      omega
    · exact MTruncate.no_fork_after_failed_wait inv.endpoint.monitor
        (fun j lt => Launch.send82Quiet_of_invariant inv j (Nat.le_of_lt lt))
        get seen who nr result neg (by omega) idx call who' nr' result'
  have fold : (h.drop m).foldl childAfter (outstandingChild (h.take m)) = some tid := by
    simpa only [outstandingChild, ← List.foldl_append, List.take_append_drop] using out
  have was : outstandingChild (h.take m) = some tid := by
    rcases MTruncate.fold_noFork (h.drop m) (outstandingChild (h.take m)) quiet with same | gone
    · exact same.symm.trans fold
    · rw [gone] at fold; contradiction
  obtain ⟨v, prior⟩ := inv.prefix m x get
  obtain ⟨bound, value⟩ := List.getElem?_eq_some_iff.mp get
  have cut : h = h.take m ++ x :: h.drop (m + 1) := by
    calc
      h = h.take m ++ h.drop m := (List.take_append_drop m h).symm
      _ = _ := by rw [List.drop_eq_getElem_cons bound, value]
  have src0 := Kept.src_prefix src cut
  have absent := returnedWaitRemoves prior src0 (reached_edge_step inv.reached (List.mem_of_getElem? get))
    seen who nr (by simp [result]) arg was
  rw [inv.endpoint.refined.lifetime.gone tid m x out get was absent
    (fun y mem c' n' call who' nr' result' => (quiet y mem c' n' call who' nr' result').elim)] at has
  contradiction

end ProvableZdr.Gate.Proof.Sub.ChildReadEnds
