import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.ParentFrameReserve
import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.ParentWindowCarry
import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.ReadyUnreserved
import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.ParentFailEntry
import ProvableZdr.Gate.Proof.WriteCensus.Rows.W400980P1
import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.ParentDocState
import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.ParentDocMarker
import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.Src.ExitByte

/-! # The DOC write and its continuation record

At the DOC CALL `0x400d8b` the session sends the document frame and continues in `.load key`.
The record of `.load key` is the state byte 1, the attested key and the cursor before READY:
* the key: the invariant's `attested` clause at the document site (`AttestedKey`); the step to the
  CALL loads the descriptor and writes no memory (`frame_registers`);
* `w.ready = false` and `w.next = 0`: READY is not sent yet (`ready_unreserved`);
* the state byte 1: `doc_window`, carried (`window_carry`, row `docTag`) from the DOC marker
  `0x400d56`, where `record_phase` has returned a non-negative length on the ATTEST path, to the
  CALL. Between them PID 1 builds the frame header at `0x5510e1 .. 0x5510e8` and makes no call, so
  the state byte is the one at the marker. There it is `doc_record_return`: `gate_phase` stores 1
  at `0x402d77` on the ATTEST path before the attestation request (`docState_byte`), and the byte
  stays until the ATTEST copy's CALL `0x40309a` (`docState`), through `gate_phase`'s return to the
  `test` at `0x400d4d` (`docExitByte_src`) and on to the marker (`docMarker_src`).

`reserve_of_record` turns the record into the DOC reservation. -/

namespace ProvableZdr.Gate.Proof.QuietRest.ParentWire
open Spec Spec.Gate LinuxUser LinuxUserProofs Pid1Entries.Reply Sub.Kept

/-- From the DOC marker `0x400d56` (anchor; it stores the magic at `0x5510e1`) to the CALL's
setup `0x400d88`: the state byte. -/
def docTag : Row where
  anchors := [.at 0x400d56]
  live := [⟨0x400d60, 0x400d88, []⟩]
  bytes := [(0x5510e0, 0x5510e1)]

set_option maxRecDepth 100000 in
theorem docTag_closed : docTag.closed = true := by decide +kernel

/-- Record return: at the DOC marker `0x400d56`, which PID 1 reaches once `record_phase` has
returned a non-negative length on the ATTEST path, the state byte is 1. -/
def DocRecordReturn : Prop :=
  ∀ {h s w}, Invariant installed h s w → SourceFacts h s → Control.selected s →
    s.RIP.toNat = ReleasePC.document → bytesAt s 0x5510e0 (octets [1])

/-- At the DOC marker the state byte is 1. Back from the marker to the `test` at `0x400d4d`, RAX
nonnegative and the byte unchanged (`docMarker_src`); from there back to the ATTEST copy's CALL
`0x40309a`, the byte unchanged (`docExitByte_src`); there it is 1 (`docState_byte`). -/
theorem doc_record_return : DocRecordReturn := by
  intro h s w inv src sel pc
  obtain ⟨_, _, _, _, _, inv0, src0, sel0, ip0, sign, byte0⟩ :=
    Pid1Entries.State.docMarker_src (Pid1Entries.State.stateStepS_of_spill Pid1Prov.outputSpill)
      inv src sel pc
  obtain ⟨_, _, _, _, _, _, inv1, src1, sel1, _, ip1, byte1⟩ :=
    Sub.AttestIoctl.Doc.docExitByte_src inv0 src0 sel0 ip0 sign
  have one : Control.gateByte s 0x5510e0 = some 1 :=
    byte0.trans (byte1.trans (Pid1Entries.State.docState_byte inv1 src1 sel1 ip1))
  have m := inv.endpoint.refined.machine
  obtain ⟨ref, _, sid⟩ := m.user sel
  have task : s.external.task? pid1 = some ref.task := Option.get_mem ref.present
  obtain ⟨_, _, _, sp, _, vm, _⟩ := m.images.source
  have space : s.external.space? ref.task.space = some sp := by rw [sid]; exact vm
  apply Receive.bytesAt_of_observed_bytes task space
  intro ⟨k, lt⟩
  have k0 : k = 0 := by change k < 1 at lt; omega
  subst k0
  exact one

/-- At the DOC CALL the state byte is 1: `doc_record_return` at the marker, carried by `docTag`. -/
theorem doc_window {h s w i u es} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (run : Engine.step P s (.run i) = .next u es)
    (on : Control.selected u) (pc : u.RIP.toNat = ReleasePC.documentWrite) :
    bytesAt u 0x5510e0 (octets [1]) := by
  have fromPC := gate_sources [0x400d88] [0x400d8b] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide) inv src sel run on (by rw [pc]; decide)
  have ip : s.RIP.toNat = 0x400d88 := List.mem_singleton.mp fromPC
  have target : u.RIP.toNat ∈ ReleasePC.frameWrites := by rw [pc]; decide
  obtain ⟨h0, e0, w0, rest, i0, -, inv0, src0, sel0, -, step0, anch, -, bytes, -, -, -⟩ :=
    window_carry docTag docTag_closed (fun _ mem => by simp [docTag] at mem)
      (fun p mem => by
        simp only [docTag, List.mem_singleton] at mem
        subst mem
        exact PhaseSrc.calls_quiet (by decide +kernel) (by decide +kernel))
      (fun _ mem => by simp [docTag] at mem) (by decide +kernel) inv src sel run on target
      ⟨⟨0x400d60, 0x400d88, []⟩, by simp [docTag],
        by change 0x400d60 ≤ s.RIP.toNat; omega, by change s.RIP.toNat ≤ 0x400d88; omega,
        List.nil_prefix⟩
  have ip0 : e0.before.RIP.toNat = 0x400d56 := by
    rcases anch with ⟨_, p, mem, lo, hi, _⟩ | ⟨p, mem, _⟩
    · simp only [docTag, List.mem_singleton] at mem
      subst mem
      exact Nat.le_antisymm hi lo
    · simp [docTag] at mem
  have tag0 := doc_record_return inv0 src0 sel0 ip0
  -- the marker's store `0x5510e1 .. 0x5510e4` and the setup step `0x400d88` miss the state byte
  have marker : Control.gateByte e0.after 0x5510e0 = Control.gateByte e0.before 0x5510e0 :=
    (WriteCensus.W400980P1.write400d56 inv0 sel0 (BitVec.eq_of_toNat_eq ip0) step0).1 0x5510e0
      (by
        rintro ⟨j, hj, e⟩
        rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl <;>
          exact absurd e (by decide))
  have setup : Control.gateByte u 0x5510e0 = Control.gateByte s 0x5510e0 :=
    (WriteCensus.W400980P1.write400d88 inv sel (BitVec.eq_of_toNat_eq ip) run).1 0x5510e0
      (fun write => write)
  have kept : Control.gateByte s 0x5510e0 = Control.gateByte e0.after 0x5510e0 :=
    bytes 0x5510e0 ⟨(0x5510e0, 0x5510e1), by simp [docTag], by decide, by decide⟩
  refine Receive.bytesAt_of_gateByte_eq tag0 (by decide) fun j hj => ?_
  have zero : j = 0 := by
    have one : (octets [1]).size = 1 := rfl
    omega
  subst zero
  exact setup.trans (kept.trans marker)

/-- The DOC write `0x400d8b` is authorized and the record holds the LOAD continuation. -/
theorem doc_authorized {h s w i u es f next} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (hist : h ≠ []) (sel : Control.selected s) (run : Engine.step P s (.run i) = .next u es)
    (quiet : NoEmission h s (.run i) u es) (cut : CutArrival h s (.run i) u es w)
    (on : Control.selected u) (pc : u.RIP.toNat = ReleasePC.documentWrite)
    (phase : (monAt installed h).session.phase = .sending f next) :
    ∃ b j, Reserve (rxAt installed h) w.ready w.next f b j ∧ SendRecord u (rxAt installed h) f next w := by
  have target : u.RIP.toNat ∈ ReleasePC.frameWrites := by rw [pc]; decide
  obtain ⟨f', next', phase', bytes, count⟩ := (cut inv.endpoint.memory).send on.1 target
  have prior : (monAt installed h).session.phase = .sending f' next' := by
    simpa only [quiet.2.2.2.2] using phase'
  rw [phase] at prior
  cases prior
  obtain ⟨owner, kind⟩ := frame_kinds inv src sel run on target phase bytes count
  have docKind : writeKind ReleasePC.documentWrite = some 0x81 := by decide
  rw [pc, docKind] at kind
  have kind81 : f.kind = 0x81 := (Option.some.inj kind).symm
  -- The continuation of the document frame.
  obtain ⟨key, rfl⟩ : ∃ key, next = .load key := by
    have prov := prov_monAt h
    rw [phase] at prov
    rcases prov with ⟨rfl, -⟩ | ⟨-, sk, rfl⟩ | ⟨keys, sealed, -⟩ | ⟨keys, j, plain, sealed, -⟩
    · exact absurd kind81 (by decide)
    · exact ⟨sk, rfl⟩
    · rw [sealReady_kind sealed] at kind81; exact absurd kind81 (by decide)
    · rw [Contracts.Attempt.sealRep_kind sealed] at kind81; exact absurd kind81 (by decide)
  -- The attested key at the document site.
  have site : siteAt h s = .document := by
    rw [kind81] at owner
    cases hs : siteAt h s <;> rw [hs] at owner <;> first | rfl | (simp [Site.output] at owner)
  have att := (inv.endpoint.refined.wire hist).attested key (by rw [site]; decide) (.inr ⟨f, phase⟩)
  obtain ⟨ext, -, -⟩ := frame_registers inv src sel run on target
  have keyU : bytesAt u 0x451040 key := by
    unfold bytesAt
    rw [show memory u pid1 0x451040 key.size = memory s pid1 0x451040 key.size by simp only [memory, ext]]
    exact att.scalar
  -- The cursor before READY.
  have index : w.next = 0 := by
    rcases inv.index.next 0 (by rw [phase]; rfl) with eq | ⟨g, nx, other, k82, -⟩
    · exact eq
    · rw [phase] at other
      cases other
      rw [kind81] at k82
      exact absurd k82 (by decide)
  have tag := doc_window inv src sel run on pc
  have ready := (ready_unreserved inv src hist sel run quiet cut on target
    (by unfold ReadyUnsent; rw [phase]; trivial)).1
  have record : SendRecord u (rxAt installed h) f (.load key) w := by
    show RecordMemory u (rxAt installed h) (.load key) w.ready w.next
    exact ⟨tag, att.derived, att.scalarSize, keyU, ready, index⟩
  obtain ⟨b, j, reserve⟩ := reserve_of_record inv phase record
    (fun k85 => by rw [kind81] at k85; exact absurd k85 (by decide))
    (fun _ _ _ _ paused => by cases paused)
  exact ⟨b, j, reserve, record⟩

end ProvableZdr.Gate.Proof.QuietRest.ParentWire
