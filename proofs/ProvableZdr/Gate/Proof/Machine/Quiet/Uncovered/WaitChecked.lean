import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.WaitMarks

namespace ProvableZdr.Gate.Proof.QuietRest.WaitAfter
open Spec Spec.Gate LinuxUser LinuxUser.Machine Census.Prov Sub.Kept

def containsPosition (dst : Nat) (chain : List Nat) (accept : Mark → Bool) : Bool :=
  spans.any fun p => p.has dst && p.chain.isPrefixOf chain && accept (mark dst p.chain)

def nextPosition (pc : Nat) (a : Mark) (dst : Nat) (chain : List Nat) : Bool :=
  containsPosition dst chain (transfers pc a) || branches.contains (pc, dst)

def checkedRoute (pc : Nat) (chain : List Nat) (a : Mark) : Flow → Bool
  | .next ts => ts.all fun dst => nextPosition pc a dst (if pc == 0x400083 then [] else chain)
  | .call dst _ => containsPosition dst (pc :: chain) (transfers pc a)
  | .syscall dst => a == .free && containsPosition dst chain (· == .free)
  | .ret =>
    match chain with
    | [] => successors.all fun row =>
        match row.2 with
        | .call dst cont => dst != fnOf pc || containsPosition cont [] (transfers pc a)
        | _ => true
    | c :: rest =>
        match successors.lookup c with
        | some (.call _ cont) => containsPosition cont rest (transfers pc a)
        | _ => false
  | .invalid => false

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem checkedRoutes : spans.all (fun p => successors.all (fun row =>
    !p.has row.1 || row.1 == ReleasePC.readFrame || checkedRoute row.1 p.chain (mark row.1 p.chain) row.2)) = true := by
  decide +kernel

theorem position_of_contains {h dst chain accept} (pre : chain <+: callSites h)
    (hit : containsPosition dst chain accept) :
    ∃ p ∈ spans, p.has dst = true ∧ p.chain <+: callSites h ∧ accept (mark dst p.chain) = true := by
  obtain ⟨p,mem,test⟩ := List.any_eq_true.mp hit
  simp only [Bool.and_eq_true] at test
  exact ⟨p,mem,test.1.1,(List.isPrefixOf_iff_prefix.mp test.1.2).trans pre,test.2⟩

end ProvableZdr.Gate.Proof.QuietRest.WaitAfter
