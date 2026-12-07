import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.ParentFailTail
import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.ParentFailReqOrigin
import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.ParentReqKeep
import ProvableZdr.Gate.Proof.WriteCensus.Rows.W400980P1

/-! # Path (2) of `fail_window`: the REQ jumps into the FAIL header

At a jump of the REQ/END failure path (`reqJumps`: `0x40100a`, `0x40102b`, `0x40105a`) the row
`ReqKeep.reqKeep` holds: PID 1's last anchor step `e0` was the REQ/END marker `0x400e89`, every edge
from `e0` on is quiet (`row_quiet_src`: no SYSCALL lies on the row), and the static block is the
one after `e0`. The marker (`mov $0x44e040,%rdi`) stores nothing (`W400980P1.write400e89`), so the
static block is the one at `e0.before`, where `req_origin` gives `FailOrigin`. -/

namespace ProvableZdr.Gate.Proof.QuietRest.ParentWire
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs Pid1Entries Sub.Kept
open Sub.SealSite (QuietEdge)
open ReqKeep (reqKeep reqKeep_holds keep_q)

/-- **Path (2)**: at a REQ-path jump, `FailOrigin` at the REQ/END marker, with only quiet edges
since and the static block unchanged. -/
theorem req_jump_origin : ReqJumpOrigin := by
  intro h s w _ _ _ inv src sel _ _ pc
  have range : 0x401005 ≤ s.RIP.toNat ∧ s.RIP.toNat ≤ 0x40105a := by
    simp only [reqJumps, List.mem_cons, List.not_mem_nil, or_false] at pc
    omega
  have live : ∃ p ∈ reqKeep.live, onSpan h (Machine.ThreadContext.capture s) p :=
    ⟨⟨0x401005, 0x40105a, []⟩, by simp [reqKeep, State.reqState], range.1, range.2, List.nil_prefix⟩
  obtain ⟨hA, e0, wA, rest, i0, split, invA, dec, sel0, anch, _, bytes, stay, _⟩ :=
    reqKeep_holds inv src _ (here_capture sel) live
  have pc0 : e0.before.RIP.toNat = 0x400e89 := by
    rcases anch with ⟨_, p, mem, lo, hi, _⟩ | ⟨p, mem, _⟩
    · simp only [reqKeep, List.mem_cons, List.mem_nil_iff, or_false] at mem
      subst mem
      exact Nat.le_antisymm hi lo
    · simp [reqKeep] at mem
  have srcA := src_prefix src split
  have src' : SourceFacts (hA ++ e0 :: rest) s := split ▸ src
  have quiet := row_quiet_src (r := reqKeep) (by decide +kernel) src' dec stay
  have step0 := PhaseSrc.anchor_step inv split dec
  have markKeeps : ∀ a, Control.gateByte e0.after a = Control.gateByte e0.before a := fun a =>
    (WriteCensus.W400980P1.write400e89 invA sel0 (BitVec.eq_of_toNat_eq pc0) step0).1 a (fun x => x)
  exact ⟨hA, e0.before, e0 :: rest, split, req_origin invA srcA sel0 pc0, quiet,
    fun a st => (bytes a (keep_q st)).trans (markKeeps a)⟩

end ProvableZdr.Gate.Proof.QuietRest.ParentWire
