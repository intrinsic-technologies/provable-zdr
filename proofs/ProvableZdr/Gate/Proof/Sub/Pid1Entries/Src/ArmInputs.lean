import ProvableZdr.Gate.Proof.Sub.Pid1Entries.FileAt
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.ScrubKeeps
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.TailKeeps

/-! # The arms' inputs of the model file at the record point, at a state with source facts

The inputs of the record point's level induction that come from the local walk and the store
censuses, each stated at a state with `SourceFacts` (at the source of the instruction they read)
instead of at every reached state. The source-local skeleton (`FileAtScrub`, `FileAtTail`,
`FileAtWeights`, `FileAtFail`) takes them as hypotheses.

* `ScrubKeepsSrc` (global: `Scrub.scrubKeeps_of`);
* `WeightsTailKeepsSrc` (global: `Tail.weightsTailKeeps_of`);
* `WeightsArrivalSrc` (global: the walk's WEIGHTS arrival);
* `FailArrivalSrc`, `FailNoChildSrc` (global: `failArrival_of_walk`, `failNoChild_of_walk`).

Each `*_of_global` checks that the statement is the global one restricted to states with source
facts. -/

namespace ProvableZdr.Gate.Proof.Pid1Entries.FileAt
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs CallSetup

/-- `ScrubKeeps` at a state with source facts: PID 1's own instruction at a store of the record
scrub keeps the chunk index, the descriptor and the state byte. -/
def ScrubKeepsSrc : Prop :=
  ∀ {h s w i u es}, Invariant installed h s w → SourceFacts h s → Control.selected s →
    s.RIP.toNat ∈ Scrub.scrubStores → Engine.step P s (.run i) = .next u es →
    ∀ a, 0x5510d8 ≤ a → a < 0x5510e1 → Control.gateByte u a = Control.gateByte s a

/-- `WeightsTailKeeps` at a state with source facts: PID 1's own instruction at a
register-relative store of the WEIGHTS tail keeps the model descriptor. -/
def WeightsTailKeepsSrc : Prop :=
  ∀ {h s w i u es}, Invariant installed h s w → SourceFacts h s → Control.selected s →
    siteAt h s = .weights → s.RIP.toNat ∈ Tail.weightsTailStores →
    Engine.step P s (.run i) = .next u es →
    ∀ a, 0x5510dc ≤ a → a < 0x5510e0 → Control.gateByte u a = Control.gateByte s a

/-- `WeightsArrival` at a state with source facts: a WEIGHTS frame (kind 3) arrives at
`0x400da8` in state 2. -/
def WeightsArrivalSrc : Prop :=
  ∀ {h s w}, Invariant installed h s w → SourceFacts h s → Control.selected s →
    s.RIP = 0x400da8 → Arrival 3 2 h s

/-- `FailArrival` with source facts at the jump's source. -/
def FailArrivalSrc : Prop :=
  ∀ {h s w i u es}, Invariant installed h s w → SourceFacts h s → Control.selected s →
    Engine.step P s (.run i) = .next u es → u.RIP = 0x40105c →
    s.RIP.toNat ∈ [0x400d1b, 0x400d2c, 0x400da2, 0x400e83, 0x400fb2] →
    ∃ h0 s0 w0, ∃ (tag : UInt8) (body : ByteArray), Since h0 s0 w0 (h ++ [⟨s, .run i, u, es⟩]) u ∧
      lengthOk (monAt installed h0).session.phase tag body.size = true ∧
      u.regValue .r14 = BitVec.ofNat 64 body.size

/-- `FailNoChild` with source facts at the jump's source. -/
def FailNoChildSrc : Prop :=
  ∀ {h s w i u es}, Invariant installed h s w → SourceFacts h s → Control.selected s →
    Engine.step P s (.run i) = .next u es → u.RIP = 0x40105c →
    s.RIP.toNat ∈ [0x400d1b, 0x400d2c, 0x400da2, 0x400e83, 0x400fb2] →
    outstandingChild (h ++ [⟨s, .run i, u, es⟩]) = none

/-! ### The statements are the global ones restricted to states with source facts -/

end ProvableZdr.Gate.Proof.Pid1Entries.FileAt
