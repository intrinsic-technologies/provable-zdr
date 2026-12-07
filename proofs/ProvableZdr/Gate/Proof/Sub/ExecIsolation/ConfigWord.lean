import ProvableZdr.Gate.Proof.Sub.ExecIsolation.KillSrc.ConfigWord
import ProvableZdr.Gate.Proof.Sub.ExecIsolation.ConfigCalls
import ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.NoChild.ReplyOffset
import ProvableZdr.Gate.Proof.Pid1Prov.ForkMonitorSource

/-! # CONFIG words are kept from their boot store

`gate_main` stores CONFIG at boot, word by word, and nothing else writes CONFIG
`[0x44e008, 0x44e040)`: no later store of PID 1 (the rows' `closed` checks) and no call's
copy-out or crypto output (`ConfigCalls.configCallMisses`).

`configWord_of_row` is the general lemma. Given a kept row anchored at a word's boot store `store`
that keeps the word's eight bytes, at every PID-1 state on the row's live positions the word is
the stored `value`. The row's live set is the backward closure of the use in the position graph,
so it holds at every reached PID-1 state from which the use can be reached without passing the
store again. Instances:
* `killWord_at`: CONFIG+0x28 = 0x44e030 is 499700 (boot store 0x400b0a) at the kill-offset load
  0x4036b3, through `killWordRow` (the live set of `replyOffsetRow` plus
  0x400b15);
* `replyWord_at`: CONFIG+0x30 = 0x44e038 is 500200 (boot store 0x400b15) at every position of
  `replyOffsetRow`, among them the CONFIG read 0x4036ab and the spill 0x402bdf. This discharges:
  - the `memLoad read.before.external 0x44e038 64 = 500200` premise of
    `Pid1Prov.monitorChannels_at_fork_of_table` (`Pid1Prov/ForkMonitorSource.lean`), as
    `monitorChannels_at_fork_of_spill`;
  - `ReplyOffsetApart` (`replyOffsetApart_of`) and `ReplyOffsetAtSpill`
    (`replyOffsetAtSpill_of_spill`).

Premise: `Sub.Kept.SlotCalls.OutputSpill` (explicit hypothesis). It is the
record-pointer spill of the output read, which places that read's buffer above CONFIG. -/

namespace ProvableZdr.Gate.Proof.Sub.ExecIsolation.ConfigWord
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs X86Proofs CallSetup
open Sub.Kept ConfigCalls
open Sub.Kept.SlotCalls (OutputSpill)

/-- A CONFIG word kept by a closed row from its boot store: at every PID-1 state on the row's
live positions the word holds the stored value. -/
theorem configWord_of_row (r : Row) (closed : r.closed = true) {store : Nat} {word value : BitVec 64}
    (anchors : r.anchors = [⟨store, store, []⟩]) (returns : r.returns = []) (hand : r.byHand = [])
    (dead : r.dead = []) (inside : InConfig r.Q) (bytes : (word.toNat, word.toNat + 8) ∈ r.bytes)
    (lo : 0x408000 ≤ word.toNat) (hi : word.toNat + 8 ≤ 0x554728)
    (stores : ∀ {h s w i u es}, Invariant installed h s w → Control.selected s → s.RIP.toNat = store →
      Engine.step P s (.run i) = .next u es → memLoad u.external word 64 = value ∧ Control.selected u)
    (spill : OutputSpill) {h : List Edge} {s : KernelState} {w : Cursor}
    (inv : Invariant installed h s w) (sel : Control.selected s)
    (live : ∃ p ∈ r.live, onSpan h (ThreadContext.capture s) p) :
    memLoad s.external word 64 = value :=
  configWord_of_row_src r closed anchors returns hand dead inside bytes lo hi stores spill inv inv.sourceFacts sel
    live

/-! ## CONFIG+0x28: the kill offset 499700 (rows in `KillSrc/ConfigWord.lean`) -/

/-! ## CONFIG+0x30: the reply offset 500200 -/

theorem replyRow_inside : InConfig Pid1OpenSites.NoChild.replyOffsetRow.Q := by
  intro a ⟨p, mem, lo, hi⟩
  simp only [Pid1OpenSites.NoChild.replyOffsetRow, List.mem_cons, List.mem_nil_iff, or_false] at mem
  subst mem; dsimp only at lo hi; omega

/-- The boot store of the reply offset. -/
theorem replyWord_store {h s w i u es} (inv : Invariant installed h s w) (on : Control.selected s)
    (pc : s.RIP.toNat = 0x400b15) (step : Engine.step P s (.run i) = .next u es) :
    memLoad u.external 0x44e038 64 = 500200 ∧ Control.selected u := by
  have ip : s.RIP = 0x400b15 := BitVec.eq_of_toNat_eq pc
  refine ⟨Census.Prov.configuredReply_at_store inv on ip step, ?_⟩
  have ext := (Census.F400980P0.row400b15.step inv.endpoint.refined.machine on ip step).2
  unfold Control.selected; rw [ext]; exact on

/-- The reply offset at every position of `replyOffsetRow`. -/
theorem replyWord_at (spill : OutputSpill) {h : List Edge} {s : KernelState} {w : Cursor}
    (inv : Invariant installed h s w) (sel : Control.selected s)
    (live : ∃ p ∈ Pid1OpenSites.NoChild.replyOffsetRow.live, onSpan h (ThreadContext.capture s) p) :
    memLoad s.external 0x44e038 64 = 500200 :=
  configWord_of_row _ Pid1OpenSites.NoChild.replyOffsetRow_closed rfl rfl rfl rfl replyRow_inside
    (by simp [Pid1OpenSites.NoChild.replyOffsetRow]) (by decide) (by decide) replyWord_store spill inv sel live

/-- The reply offset at a gate PC of `gate_phase`'s preparation body `0x40133a .. 0x40443f`
(among them the CONFIG read 0x4036ab and the spill 0x402bdf). -/
theorem replyWord_at_pc (spill : OutputSpill) {h : List Edge} {s : KernelState} {w : Cursor}
    (inv : Invariant installed h s w) (sel : Control.selected s) (lo : 0x40133a ≤ s.RIP.toNat)
    (hi : s.RIP.toNat ≤ 0x40443f) : memLoad s.external 0x44e038 64 = 500200 :=
  replyWord_at spill inv sel ⟨⟨0x40133a, 0x40443f, []⟩, by simp [Pid1OpenSites.NoChild.replyOffsetRow],
    lo, hi, List.nil_prefix⟩

/-- `ReplyOffsetApart`, from the output spill. -/
theorem replyOffsetApart_of (spill : OutputSpill) : Pid1OpenSites.NoChild.ReplyOffsetApart :=
  configCallMisses spill replyRow_inside

/-- `ReplyOffsetAtSpill` (F2), from the output spill. -/
theorem replyOffsetAtSpill_of_spill (spill : OutputSpill) : Pid1OpenSites.NoChild.ReplyOffsetAtSpill :=
  fun inv sel pc => replyWord_at_pc spill inv sel (by rw [pc]; decide) (by rw [pc]; decide)

end ProvableZdr.Gate.Proof.Sub.ExecIsolation.ConfigWord
