import ProvableZdr.Gate.Proof.Skeleton.ZdrInstance
import ProvableZdr.Gate.Proof.Skeleton.FaithfulInstance

/-!
# Solution for the gate: the two top theorems, as the instance modules have them

The comparator's solution module for check-statements.sh. It adds nothing: the theorems
named in check/gate-comparator.json are the instances' own, reached through the two imports.
check-statements.sh copies this file to `proofs/ProvableZdr/GateSolution.lean`.
-/
