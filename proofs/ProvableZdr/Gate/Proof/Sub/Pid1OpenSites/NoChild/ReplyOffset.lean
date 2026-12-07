import ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.NoChild.ReplyOffsetRow
import ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.NoChild.Facts
import ProvableZdr.Gate.Proof.Sub.Kept.OfInv
import ProvableZdr.Gate.Proof.Sub.Kept.BodyLength
import ProvableZdr.Gate.Census.Prov.ConfigStores
import ProvableZdr.Gate.Contracts.Cleanup.History

/-! # F2: the configured reply offset at the CONFIG-pointer spill

At a selected arrival at `0x402bdf`, `replyOffsetRow` (`NoChild/ReplyOffsetRow.lean`) is live, so
there is a last execution of its anchor, the boot store `0x400b15 movq $0x7a1e8, 0x44e038`, and
the eight bytes at `0x44e038` are the same now as right after it
(`Census.Prov.configuredReply_at_store`): the word is 500200.

The engine needs, besides the closed row, the kernel writes and crypto outputs of the calls made
at live positions to miss those bytes (`ReplyOffsetApart`, `Sub.Kept.CallMisses` for this row):
no store of a live instruction writes them (`replyOffsetRow_closed`), but `Row.closed` does not
look at a call's copy-out. It plays the role `PhaseSaveApart` plays for
`phaseR14Slot`. -/

namespace ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.NoChild
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs X86Proofs
open ProvableZdr.Gate.Proof.Sub.Kept

/-- The kernel writes and crypto outputs of every call PID 1 makes at a live position of
`replyOffsetRow` miss CONFIG+0x30 `[0x44e038, 0x44e040)`. -/
def ReplyOffsetApart : Prop := ∀ p ∈ replyOffsetRow.live, CallMisses replyOffsetRow p

/-- F2 from the engine's parts at every reachable state and the call disjointness. -/
theorem replyOffsetAtSpill_of (parts : ∀ {h s w}, Invariant installed h s w → Parts h s)
    (apart : ReplyOffsetApart) : ReplyOffsetAtSpill := by
  intro h s w inv sel pc
  have past : ∀ {pre x tail}, h = pre ++ x :: tail → Parts pre x.before := by
    intro pre x tail split
    obtain ⟨_, inv'⟩ := inv_split inv split
    exact parts inv'
  have holds := Row.holds_of_parts replyOffsetRow replyOffsetRow_closed (by simp [replyOffsetRow]) apart
    (by simp [replyOffsetRow]) inv (parts inv) past
  have onLive : ∃ p ∈ replyOffsetRow.live, onSpan h (ThreadContext.capture s) p :=
    ⟨⟨0x40133a, 0x40443f, []⟩, by simp [replyOffsetRow],
      by show 0x40133a ≤ s.RIP.toNat; rw [pc]; decide,
      by show s.RIP.toNat ≤ 0x40443f; rw [pc]; decide, List.nil_prefix⟩
  obtain ⟨h0, e0, _, rest, i, hEq, inv0, dec, sel0, anch, _, bytes, _, _⟩ :=
    holds _ (here_capture sel) onLive
  rcases anch with ⟨_, p, pm, pon⟩ | ⟨p, pm, _⟩
  · simp only [replyOffsetRow, List.mem_cons, List.not_mem_nil, or_false] at pm
    subst pm
    obtain ⟨ipN, _⟩ := rip_of_on pon
    have ip0 : e0.before.RIP = 0x400b15 := BitVec.eq_of_toNat_eq ipN
    have st := (after_edge (hEq ▸ inv.reached)).1
    rw [dec] at st
    have stored := Census.Prov.configuredReply_at_store inv0 sel0 ip0 st
    have ext := (Census.F400980P0.row400b15.step inv0.endpoint.refined.machine sel0 ip0 st).2
    have selA : Control.selected e0.after := by
      unfold Control.selected; rw [ext]; exact sel0
    obtain ⟨_, invA⟩ := Cleanup.archived_edge_successor (hEq ▸ inv)
    rw [← stored]
    exact Receive.memLoad_of_gateByte_eq invA.endpoint.refined.machine selA inv.endpoint.refined.machine sel
      (by decide) (by decide) (by decide) (fun j hj => bytes _ ⟨(0x44e038, 0x44e040),
        by simp [replyOffsetRow], by change 0x44e038 ≤ 0x44e038 + j; omega,
        by change j < 64 / 8 at hj; change 0x44e038 + j < 0x44e040; omega⟩)
  · simp [replyOffsetRow] at pm

/-- F2 with the engine's parts from the main proof's source facts. -/
theorem replyOffsetAtSpill (apart : ReplyOffsetApart) : ReplyOffsetAtSpill :=
  replyOffsetAtSpill_of parts_of_inv apart

end ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.NoChild
