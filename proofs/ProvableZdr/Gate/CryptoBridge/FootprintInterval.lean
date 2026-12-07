import ProvableZdr.Gate.CryptoBridge.Footprint
import ProvableZdr.Gate.CryptoBridge.Interval

namespace ProvableZdr.Gate.CryptoBridge

open X86 X86Proofs LinuxUser LinuxUserProofs.Bridge
open ProvableZdr.Spec.Gate (Edge memory)

/-- The caller's range has its entry value at every edge and at the interval endpoint.
An engine-child turn only needs the corresponding PID memory frame; it can change its own state. -/
theorem Edges.caller_memory {tid allow k edges v} (trace : Edges tid allow k edges v)
    {inside : Nat → Prop} {writes : KernelState → StepInputs → List Write}
    {I : KernelState → Prop} (base n : Nat) (bound : base + n ≤ 2^64)
    (outside : ∀ j < n, ¬inside (base+j))
    (framed : ∀ e ∈ edges, FramedEdge tid allow I
      (fun s i u => FootprintFrame (writes s i) inside s u) e)
    (peer : ∀ e ∈ edges, Other tid e.before e.decision →
      memory e.after tid base n = memory e.before tid base n) :
    (∀ e ∈ edges, memory e.before tid base n = memory k tid base n ∧
      memory e.after tid base n = memory k tid base n) ∧
    memory v tid base n = memory k tid base n := by
  induction trace with
  | nil => exact ⟨by simp, rfl⟩
  | @cons s d u es more v step allowed later ih =>
    obtain ⟨⟨_, _, own | other⟩, ownFrame⟩ := framed _ List.mem_cons_self
    all_goals
      have next : memory u tid base n = memory s tid base n := by
        first
        | obtain ⟨i, which, selected, ⟨ref, _, _⟩, _⟩ := own
          exact (ownFrame i which selected).memory ref base n bound outside
        | exact peer _ List.mem_cons_self other.1
      obtain ⟨tailEq, last⟩ := ih (fun e mem => framed e (List.mem_cons_of_mem _ mem))
        (fun e mem => peer e (List.mem_cons_of_mem _ mem))
      refine ⟨?_, last.trans next⟩
      intro e mem
      rcases List.mem_cons.mp mem with rfl | tailMem
      · exact ⟨rfl, next⟩
      · obtain ⟨before, after⟩ := tailEq e tailMem
        exact ⟨before.trans next, after.trans next⟩

end ProvableZdr.Gate.CryptoBridge
