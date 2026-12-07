import ProvableZdr.Gate.Proof.Sub.Kept.Closed
import ProvableZdr.Gate.Proof.Sub.Kept.OfSrc
import ProvableZdr.Gate.Proof.Sub.ChildReadEnds.LiveChildIssue

namespace ProvableZdr.Gate.Proof.Sub.ChildReadEnds
open Spec Spec.Gate LinuxUser LinuxUser.Machine Census.Prov Kept

/-- The normal parent arm, starting at the RET of its fork wrapper. The last
instruction in the wait wrapper is the issuing SYSCALL. -/
def forkWaitRow : Row where
  anchors := [Span.at 0x400216 [0x4037a5]]
  live := [⟨0x4037aa, 0x403895, []⟩,
    ⟨0x400220, 0x400234, [0x4037d9]⟩, ⟨0x400220, 0x400234, [0x4037fd]⟩,
    ⟨0x400220, 0x400234, [0x403821]⟩, ⟨0x400330, 0x40034b, [0x403849]⟩,
    ⟨0x400280, 0x400297, [0x403860]⟩, ⟨0x400260, 0x400270, [0x403895]⟩]

/-- The error arm starts at the move passing the request to cleanup. This
instruction also has incoming edges after the reap. The call chain distinguishes
this invocation of cleanup from its other two callers. -/
def cleanupWaitRow : Row where
  anchors := [Span.at 0x4057d3 []]
  live := [Span.at 0x4057d6 [], ⟨0x400400, 0x400446, [0x4057d6]⟩,
    ⟨0x400280, 0x400297, [0x40041a, 0x4057d6]⟩,
    ⟨0x400260, 0x400270, [0x400446, 0x4057d6]⟩]

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def forkWaitSpans : List Span :=
  forkWaitRow.anchors ++ forkWaitRow.live ++ cleanupWaitRow.anchors ++ cleanupWaitRow.live

/-- The only control transfers out of the two rows. The wait continuation can
become visible only when the issuing call returns. -/
def forkWaitExits : List (Nat × Nat) :=
  [(0x4037ad, 0x403a61), (0x4037b3, 0x404444),
   (0x400415, 0x40045d), (0x400270, 0x400272)]

/-- Check the destinations with the innermost measured CALL first. A RET uses
the measured continuation of that CALL and drops exactly its frame. -/
def forkWaitSuccessors (pc : Nat) (chain : List Nat) : Flow → Bool
  | .next targets => targets.all fun dst =>
      covers forkWaitSpans dst chain || forkWaitExits.contains (pc, dst)
  | .call dst _ => covers forkWaitSpans dst (pc :: chain)
  | .syscall cont => covers forkWaitSpans cont chain || forkWaitExits.contains (pc, cont)
  | .ret =>
      match chain with
      | caller :: rest =>
        match successors.lookup caller with
        | some (.call _ cont) => covers forkWaitSpans cont rest
        | _ => false
      | [] => false
  | .invalid => false

/-- Inspect every measured source in each span, including each wrapper RET.
Both normal and error calls of wait4 end at its SYSCALL. -/
theorem forkWaitSuccessors_checked :
    forkWaitSpans.all (fun p => successors.all (fun r =>
      !p.has r.1 || forkWaitSuccessors r.1 p.chain r.2)) = true := by decide +kernel

/-- Every issuing PC left open by the blocked-wait classification lies outside
both regions, regardless of the caller stack. -/
theorem forkWait_noEarly {h ctx} (atPC : ∃ p ∈ forkWaitSpans, onSpan h ctx p) :
    ctx.RIP.toNat ∉ earlyParentIssues := by
  obtain ⟨p, mem, lo, hi, _⟩ := atPC
  intro early
  have disjoint : ∀ p ∈ forkWaitSpans, ∀ n ∈ earlyParentIssues, ¬ (p.lo ≤ n ∧ n ≤ p.hi) := by decide
  exact disjoint p mem _ early ⟨lo, hi⟩

end ProvableZdr.Gate.Proof.Sub.ChildReadEnds
