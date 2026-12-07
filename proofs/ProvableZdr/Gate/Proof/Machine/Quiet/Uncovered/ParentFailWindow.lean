import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.ParentFrameReserve
import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.ParentFailReqJump
import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.ParentArmFail

/-! # The FAIL writes and their continuation records

At the two FAIL CALLs (`0x40107b`, `0x40116a`) the session sends `fail` and continues in a
`FailNext` phase. Any cursor reserves `fail`. A `.paused` continuation needs no record (FAIL is
not a REP). Otherwise the record of the continuation is `fail_window` (`fail_window_of`,
`ParentFailTail.lean`): at `0x40107b` the read section or the REQ/END marker rejected the frame in
the phase of the last record point, whose record the walk keeps to the FAIL header
(`reject_origin`, `req_jump_origin`); at `0x40116a` the FAIL pauses (`arm_fail_paused`). -/

namespace ProvableZdr.Gate.Proof.QuietRest.ParentWire
open Spec Spec.Gate LinuxUser LinuxUserProofs Pid1Entries.Reply

/-- At a FAIL CALL that does not pause, the memory holds the record of the phase the failure
returns to. -/
theorem fail_window {h s w i u es next} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (hist : h ≠ []) (sel : Control.selected s) (run : Engine.step P s (.run i) = .next u es)
    (quiet : NoEmission h s (.run i) u es) (cut : CutArrival h s (.run i) u es w)
    (on : Control.selected u) (pc : u.RIP.toNat ∈ ReleasePC.failWrites)
    (phase : (monAt installed h).session.phase = .sending fail next) (resumes : next ≠ .paused) :
    SendRecord u (rxAt installed h) fail next w :=
  fail_window_of req_jump_origin arm_fail_paused inv src sel run on pc phase resumes

/-- The two FAIL writes are authorized and the record holds the state the failure returns to. -/
theorem fail_authorized {h s w i u es f next} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (hist : h ≠ []) (sel : Control.selected s) (run : Engine.step P s (.run i) = .next u es)
    (quiet : NoEmission h s (.run i) u es) (cut : CutArrival h s (.run i) u es w)
    (on : Control.selected u) (pc : u.RIP.toNat ∈ ReleasePC.failWrites)
    (phase : (monAt installed h).session.phase = .sending f next) :
    ∃ b j, Reserve (rxAt installed h) w.ready w.next f b j ∧ SendRecord u (rxAt installed h) f next w := by
  have target : u.RIP.toNat ∈ ReleasePC.frameWrites := by
    have sub : ∀ n ∈ ReleasePC.failWrites, n ∈ ReleasePC.frameWrites := by decide
    exact sub _ pc
  obtain ⟨f', next', phase', bytes, count⟩ := (cut inv.endpoint.memory).send on.1 target
  have prior : (monAt installed h).session.phase = .sending f' next' := by
    simpa only [quiet.2.2.2.2] using phase'
  rw [phase] at prior
  cases prior
  obtain ⟨-, kind⟩ := frame_kinds inv src sel run on target phase bytes count
  have failKind : writeKind u.RIP.toNat = some 0x84 := by
    unfold writeKind
    rw [ite_eq_left (by exact pc)]
  rw [failKind] at kind
  have kind84 : f.kind = 0x84 := (Option.some.inj kind).symm
  -- The frame is `fail`.
  have isFail : f = fail := by
    have prov := prov_monAt h
    rw [phase] at prov
    rcases prov with ⟨rfl, -⟩ | ⟨k81, -⟩ | ⟨keys, sealed, -⟩ | ⟨keys, j, plain, sealed, -⟩
    · rfl
    · rw [k81] at kind84; exact absurd kind84 (by decide)
    · rw [sealReady_kind sealed] at kind84; exact absurd kind84 (by decide)
    · rw [Contracts.Attempt.sealRep_kind sealed] at kind84; exact absurd kind84 (by decide)
  subst isFail
  have record : SendRecord u (rxAt installed h) fail next w := by
    by_cases paused : next = .paused
    · subst paused
      intro bad
      exact absurd bad (by decide)
    · exact fail_window inv src hist sel run quiet cut on pc phase paused
  obtain ⟨b, j, reserve⟩ := reserve_of_record inv phase record
    (fun k85 => absurd k85 (by decide))
    (fun _ _ _ sealed _ => absurd (Contracts.Attempt.sealRep_kind sealed) (by decide))
  exact ⟨b, j, reserve, record⟩

end ProvableZdr.Gate.Proof.QuietRest.ParentWire
