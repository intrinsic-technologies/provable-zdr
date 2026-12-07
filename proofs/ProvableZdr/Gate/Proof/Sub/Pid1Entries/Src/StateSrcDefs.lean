import ProvableZdr.Gate.Proof.Sub.Pid1Entries.StateDefs
import ProvableZdr.Gate.Proof.Sub.Kept.OfSrc

/-! # The state byte's single-step facts at a state with source facts

`StateStep` and `WriterValues` (`StateDefs.lean`) with `SourceFacts` at the step's source in place
of the engine's parts (`StateStep`) or of nothing (`WriterValues`). The rows of the send arms, of
boot and of the request arm read them along the edges after their anchor, where the archive of the
current state's source facts supplies them (`Sub.Kept.src_prefix`). -/

namespace ProvableZdr.Gate.Proof.Pid1Entries.State
open Spec Spec.Gate LinuxUser

/-- `StateStep` at a state with source facts. -/
def StateStepS : Prop :=
  ∀ {h s w d u es}, Invariant installed h s w → SourceFacts h s →
    Engine.step P s d = .next u es →
    (∀ i, d = .run i → Control.selected s → s.RIP.toNat ∉ writerPCs) →
    Control.gateByte u stateAddr = Control.gateByte s stateAddr

/-- `WriterValues` at a state with source facts. -/
def WriterValuesS : Prop :=
  ∀ {h s w i u es}, Invariant installed h s w → SourceFacts h s → Control.selected s →
    Engine.step P s (.run i) = .next u es →
    (s.RIP.toNat = 0x402d77 → Control.gateByte u stateAddr = some 1) ∧
    (s.RIP.toNat = 0x4032bb → Control.gateByte u stateAddr = some 3)

/-- The machine invariant at the source of every edge, from the archive. -/
theorem machines_of_src {h s} (src : SourceFacts h s) : ∀ x ∈ h, MachineInv x.before := by
  intro x mem
  obtain ⟨pre, tail, split⟩ := List.append_of_mem mem
  exact (src.past split).1.1

end ProvableZdr.Gate.Proof.Pid1Entries.State
