import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.ParentWeightsReturn
import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.ReadyUnreserved
import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.ParentReadyCounterZero

/-! # `ready_window` from its three parts

At the READY CALL `0x400e66`:

* the state byte, the received keys and their slots: `Ready.ready_carry_src` (with
  `WeightsSrc.exit_lane`);
* the reply counter `0`: `ready_counter_zero`;
* READY not yet reserved: `ready_unreserved`, since the READY frame (kind `0x85`, from
  `frame_kinds`) is still in flight.

`ready_window` (`ParentReadyWindow`) is `ready_window_src`. -/

namespace ProvableZdr.Gate.Proof.QuietRest.ParentWire
open Spec Spec.Gate LinuxUser LinuxUserProofs Pid1Entries.Reply

/-- **The READY window**: at the READY CALL the memory holds the first serving record and READY
is not yet reserved. -/
theorem ready_window_src {h s w i u es f keys} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (hist : h ≠ []) (sel : Control.selected s) (run : Engine.step P s (.run i) = .next u es)
    (quiet : NoEmission h s (.run i) u es) (cut : CutArrival h s (.run i) u es w)
    (on : Control.selected u) (pc : u.RIP.toNat = ReleasePC.readyWrite)
    (phase : (monAt installed h).session.phase = .sending f (.ready keys 0)) :
    bytesAt u 0x5510e0 (octets [3]) ∧ HasKeys (rxAt installed h) keys ∧ keysAt u keys ∧
      bytesAt u 0x5510d0 (littleBytes 8 0) ∧ w.ready = false := by
  -- The frame in flight is READY (kind `0x85`).
  have target : u.RIP.toNat ∈ ReleasePC.frameWrites := by rw [pc]; decide
  obtain ⟨f', next', phase', bytes, count⟩ := (cut inv.endpoint.memory).send on.1 target
  have prior : (monAt installed h).session.phase = .sending f' next' := by
    simpa only [quiet.2.2.2.2] using phase'
  rw [phase] at prior
  cases prior
  obtain ⟨-, kind⟩ := frame_kinds inv src sel run on target phase bytes count
  have readyKind : writeKind ReleasePC.readyWrite = some 0x85 := by decide
  rw [pc, readyKind] at kind
  have kind85 : f.kind = 0x85 := (Option.some.inj kind).symm
  have unsent : ReadyUnsent (monAt installed h) := by
    unfold ReadyUnsent; rw [phase]; exact kind85
  have carry := Ready.ready_carry_src inv src sel run on pc phase
  exact ⟨carry.1, carry.2.1, carry.2.2, ready_counter_zero inv src hist sel run quiet cut on pc phase,
    (ready_unreserved inv src hist sel run quiet cut on target unsent).1⟩

end ProvableZdr.Gate.Proof.QuietRest.ParentWire
