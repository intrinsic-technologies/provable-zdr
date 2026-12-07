import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.ParentFrameReserve
import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.ParentReadyWindowSrc

/-! # The READY write and its continuation record

At the READY CALL `0x400e66` the session sends the sealed READY frame and continues in
`.ready keys 0`. The reply index gives `w.next = 0`. The record (state byte 3, the keys and
their slots, the counter 0) and READY not yet reserved are `ready_window`:
`gate_phase` seals READY and stores the record on the WEIGHTS arm's last chunk (`record_phase`
at `0x400e45`, the state byte at `0x4032bb`). `reserve_of_record` turns the record into the READY
reservation. -/

namespace ProvableZdr.Gate.Proof.QuietRest.ParentWire
open Spec Spec.Gate LinuxUser LinuxUserProofs Pid1Entries.Reply

/-- At the READY CALL the memory holds the first serving record and READY is not yet reserved
(`ready_window_src`: the carry, the counter, `ready_unreserved`). -/
theorem ready_window {h s w i u es f keys} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (hist : h ≠ []) (sel : Control.selected s) (run : Engine.step P s (.run i) = .next u es)
    (quiet : NoEmission h s (.run i) u es) (cut : CutArrival h s (.run i) u es w)
    (on : Control.selected u) (pc : u.RIP.toNat = ReleasePC.readyWrite)
    (phase : (monAt installed h).session.phase = .sending f (.ready keys 0)) :
    bytesAt u 0x5510e0 (octets [3]) ∧ HasKeys (rxAt installed h) keys ∧ keysAt u keys ∧
      bytesAt u 0x5510d0 (littleBytes 8 0) ∧ w.ready = false :=
  ready_window_src inv src hist sel run quiet cut on pc phase

/-- The READY write `0x400e66` reserves the READY nonce and the record holds the first serving
state. -/
theorem ready_authorized {h s w i u es f next} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (hist : h ≠ []) (sel : Control.selected s) (run : Engine.step P s (.run i) = .next u es)
    (quiet : NoEmission h s (.run i) u es) (cut : CutArrival h s (.run i) u es w)
    (on : Control.selected u) (pc : u.RIP.toNat = ReleasePC.readyWrite)
    (phase : (monAt installed h).session.phase = .sending f next) :
    ∃ b j, Reserve (rxAt installed h) w.ready w.next f b j ∧ SendRecord u (rxAt installed h) f next w := by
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
  -- The continuation of the READY frame.
  obtain ⟨keys, rfl⟩ : ∃ keys, next = .ready keys 0 := by
    have prov := prov_monAt h
    rw [phase] at prov
    rcases prov with ⟨rfl, -⟩ | ⟨k81, -⟩ | ⟨keys, -, rfl⟩ | ⟨keys, j, plain, sealed, -⟩
    · exact absurd kind85 (by decide)
    · rw [k81] at kind85; exact absurd kind85 (by decide)
    · exact ⟨keys, rfl⟩
    · rw [Contracts.Attempt.sealRep_kind sealed] at kind85; exact absurd kind85 (by decide)
  have index : w.next = 0 := by
    rcases inv.index.next 0 (by rw [phase]; rfl) with eq | ⟨g, nx, other, k82, -⟩
    · exact eq
    · rw [phase] at other
      cases other
      rw [kind85] at k82
      exact absurd k82 (by decide)
  obtain ⟨tag, held, «slots», counter, ready⟩ := ready_window inv src hist sel run quiet cut on pc phase
  have record : SendRecord u (rxAt installed h) f (.ready keys 0) w := by
    show (if f.kind = 0x82 then RecordMemory u (rxAt installed h) (.ready keys w.next) true w.next ∧
      0 = w.next + 1 else RecordMemory u (rxAt installed h) (.ready keys 0) true 0)
    rw [ite_eq_right (by rw [kind85]; decide)]
    exact ⟨tag, held, «slots», counter, by decide, rfl, rfl⟩
  obtain ⟨b, j, reserve⟩ := reserve_of_record inv phase record (fun _ => ready)
    (fun _ _ _ _ paused => by cases paused)
  exact ⟨b, j, reserve, record⟩

end ProvableZdr.Gate.Proof.QuietRest.ParentWire
