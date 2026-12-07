import ProvableZdr.Gate.Proof.Sub.ExecIsolation.KillSrc.ConfigCalls
import ProvableZdr.Gate.Proof.Pid1Prov.ForkMonitorSource

/-! # The kill-offset CONFIG word is kept from its boot store

The part of `Sub/ExecIsolation/ConfigWord.lean` that `KillOffset` needs, at states with source facts,
without the history induction: `configWord_of_row_src` (the general lemma, on the engine copy
`KillSrc/EngineZ.lean` with the call obligations `ConfigCalls.configCallMissesZ`), the row
`killWordRow` and `killWord_at_src`: CONFIG+0x28 = 0x44e030 is 499700 (boot store 0x400b0a) at
the kill-offset load 0x4036b3. `ConfigWord.lean` keeps the Invariant-only forms and the reply
word.

Premise: `Sub.Kept.SlotCalls.OutputSpill` (the main proof proves it: `Pid1Prov.outputSpill`). -/

namespace ProvableZdr.Gate.Proof.Sub.ExecIsolation.ConfigWord
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs X86Proofs CallSetup
open Sub.Kept ConfigCalls
open Sub.Kept.SlotCalls (OutputSpill)

-- Adapted from the private `anchor_pc` (`Sub/ExecIsolation/SleepSite.lean`).
private theorem anchor_pc {r : Row} {h0 : List Edge} {e0 : Edge} {pc : Nat}
    (anchors : r.anchors = [⟨pc, pc, []⟩]) (returns : r.returns = []) (anch : r.Anchored h0 e0) :
    e0.before.RIP.toNat = pc := by
  rcases anch with ⟨_, p, mem, lo, hi, _⟩ | ⟨p, mem, _⟩
  · rw [anchors, List.mem_singleton] at mem
    subst mem
    exact Nat.le_antisymm hi lo
  · rw [returns] at mem
    cases mem

/-- A CONFIG word kept by a closed row from its boot store: at every PID-1 state on the row's
live positions the word holds the stored value. -/
theorem configWord_of_row_src (r : Row) (closed : r.closed = true) {store : Nat} {word value : BitVec 64}
    (anchors : r.anchors = [⟨store, store, []⟩]) (returns : r.returns = []) (hand : r.byHand = [])
    (dead : r.dead = []) (inside : InConfig r.Q) (bytes : (word.toNat, word.toNat + 8) ∈ r.bytes)
    (lo : 0x408000 ≤ word.toNat) (hi : word.toNat + 8 ≤ 0x554728)
    (stores : ∀ {h s w i u es}, Invariant installed h s w → Control.selected s → s.RIP.toNat = store →
      Engine.step P s (.run i) = .next u es → memLoad u.external word 64 = value ∧ Control.selected u)
    (spill : OutputSpill) {h : List Edge} {s : KernelState} {w : Cursor}
    (inv : Invariant installed h s w) (src : SourceFacts h s) (sel : Control.selected s)
    (live : ∃ p ∈ r.live, onSpan h (ThreadContext.capture s) p) :
    memLoad s.external word 64 = value := by
  have holds := KillSrc.Row.holds_srcZ r closed (by simp [hand]) (configCallMissesZ spill inside) (by simp [dead])
    inv src
  obtain ⟨h0, e0, _, rest, i, hEq, inv0, dec, sel0, anch, _, kept, _, _⟩ := holds _ (here_capture sel) live
  have st := (after_edge (hEq ▸ inv.reached)).1
  rw [dec] at st
  obtain ⟨stored, selA⟩ := stores inv0 sel0 (anchor_pc anchors returns anch) st
  obtain ⟨_, invA⟩ := Cleanup.archived_edge_successor (hEq ▸ inv)
  rw [← stored]
  exact Receive.memLoad_of_gateByte_eq invA.endpoint.refined.machine selA inv.endpoint.refined.machine sel
    lo hi (by decide) (fun j hj => kept _ ⟨_, bytes, by dsimp only; omega,
      by dsimp only; change j < 8 at hj; omega⟩)

/-! ## CONFIG+0x28: the kill offset 499700 -/

/-- CONFIG+0x28 `[0x44e030, 0x44e038)` is kept from the boot store `0x400b0a movq $0x79ff4,
0x44e030` to the kill-offset load 0x4036b3: `replyOffsetRow`'s live set (the backward closure of
`0x402bdf`, which contains 0x4036b3) and the next boot store 0x400b15. -/
def killWordRow : Row where
  anchors := [⟨0x400b0a, 0x400b0a, []⟩]
  live := [
    ⟨0x400b15, 0x400b15, []⟩,
    ⟨0x400014, 0x400046, []⟩,
    ⟨0x400b20, 0x400be6, []⟩,
    ⟨0x400bf1, 0x400c10, []⟩,
    ⟨0x400c1b, 0x400c23, []⟩,
    ⟨0x400c2e, 0x400c36, []⟩,
    ⟨0x400c41, 0x400c65, []⟩,
    ⟨0x400c6c, 0x400c74, []⟩,
    ⟨0x400c7b, 0x400c83, []⟩,
    ⟨0x400c8a, 0x400c92, []⟩,
    ⟨0x400c99, 0x400c9e, []⟩,
    ⟨0x400ca5, 0x400d93, []⟩,
    ⟨0x400d9e, 0x400e6f, []⟩,
    ⟨0x400e7a, 0x401146, []⟩,
    ⟨0x4011a0, 0x401327, []⟩,
    ⟨0x40133a, 0x40443f, []⟩,
    ⟨0x4046bb, 0x40570e, []⟩,
    ⟨0x405734, 0x405d3c, []⟩,
    ⟨0x405d48, 0x405d86, []⟩,
    ⟨0x400047, 0x400082, [0x40003e]⟩,
    ⟨0x4000c0, 0x4000d0, [0x400b79]⟩,
    ⟨0x4000c0, 0x4000d0, [0x400ceb]⟩,
    ⟨0x400160, 0x400170, [0x400d8b]⟩,
    ⟨0x400160, 0x400170, [0x400e66]⟩,
    ⟨0x400330, 0x40034b, [0x400f56]⟩,
    ⟨0x400160, 0x400170, [0x400f7d]⟩,
    ⟨0x4003b0, 0x4003c8, [0x400fdc]⟩,
    ⟨0x400160, 0x400170, [0x40107b]⟩,
    ⟨0x400140, 0x400157, [0x401453]⟩,
    ⟨0x4067f0, 0x40681e, [0x40194a]⟩,
    ⟨0x4067f0, 0x40681e, [0x401bed]⟩,
    ⟨0x4067f0, 0x40681e, [0x401c08]⟩,
    ⟨0x4067f0, 0x40681e, [0x401f30]⟩,
    ⟨0x4067f0, 0x40681e, [0x40267c]⟩,
    ⟨0x4066d0, 0x406714, [0x402bfc]⟩,
    ⟨0x400100, 0x400117, [0x402c16]⟩,
    ⟨0x400100, 0x400117, [0x402c2e]⟩,
    ⟨0x400100, 0x400117, [0x402c3f]⟩,
    ⟨0x4066d0, 0x406714, [0x402c62]⟩,
    ⟨0x4067f0, 0x40681e, [0x402d35]⟩,
    ⟨0x4066d0, 0x406714, [0x402d90]⟩,
    ⟨0x4063b0, 0x406407, [0x402df9]⟩,
    ⟨0x4063b0, 0x406407, [0x402e47]⟩,
    ⟨0x406520, 0x406577, [0x402e68]⟩,
    ⟨0x4063b0, 0x406407, [0x402e89]⟩,
    ⟨0x406520, 0x406577, [0x402eab]⟩,
    ⟨0x4000e0, 0x4000f8, [0x402efc]⟩,
    ⟨0x4062b0, 0x406304, [0x402f52]⟩,
    ⟨0x406060, 0x406299, [0x402f84]⟩,
    ⟨0x4062b0, 0x406304, [0x402fd3]⟩,
    ⟨0x406060, 0x406299, [0x403005]⟩,
    ⟨0x406310, 0x40639b, [0x40304d]⟩,
    ⟨0x4067f0, 0x40681e, [0x40309a]⟩,
    ⟨0x4066d0, 0x406714, [0x40313f]⟩,
    ⟨0x406720, 0x4067ef, [0x4031bd]⟩,
    ⟨0x400160, 0x400170, [0x4031e9]⟩,
    ⟨0x400220, 0x400234, [0x4032ad]⟩,
    ⟨0x400160, 0x400170, [0x403379]⟩,
    ⟨0x400220, 0x400234, [0x403409]⟩,
    ⟨0x4067f0, 0x40681e, [0x40342c]⟩,
    ⟨0x4067f0, 0x40681e, [0x403444]⟩,
    ⟨0x400310, 0x40032a, [0x4036db]⟩,
    ⟨0x400200, 0x400216, [0x4037a5]⟩,
    ⟨0x400220, 0x400234, [0x4037d9]⟩,
    ⟨0x400220, 0x400234, [0x4037fd]⟩,
    ⟨0x400220, 0x400234, [0x403821]⟩,
    ⟨0x400330, 0x40034b, [0x403849]⟩,
    ⟨0x400280, 0x400297, [0x403860]⟩,
    ⟨0x400260, 0x400272, [0x403895]⟩,
    ⟨0x4000c0, 0x4000d0, [0x4038d7]⟩,
    ⟨0x4066d0, 0x406714, [0x40390a]⟩,
    ⟨0x4000c0, 0x4000d0, [0x403954]⟩,
    ⟨0x400280, 0x400297, [0x40399c]⟩,
    ⟨0x400260, 0x400272, [0x4039c2]⟩,
    ⟨0x400220, 0x400234, [0x403a28]⟩,
    ⟨0x400400, 0x400509, [0x403a64]⟩,
    ⟨0x406580, 0x4065b0, [0x403af3]⟩,
    ⟨0x4065d0, 0x4066c6, [0x404c69]⟩,
    ⟨0x4000c0, 0x4000d0, [0x405781]⟩,
    ⟨0x400400, 0x400509, [0x4057d6]⟩,
    ⟨0x400400, 0x400509, [0x405d69]⟩,
    ⟨0x400280, 0x400297, [0x40041a, 0x403a64]⟩,
    ⟨0x400280, 0x400297, [0x40041a, 0x4057d6]⟩,
    ⟨0x400280, 0x400297, [0x40041a, 0x405d69]⟩,
    ⟨0x400260, 0x400272, [0x400446, 0x403a64]⟩,
    ⟨0x400260, 0x400272, [0x400446, 0x4057d6]⟩,
    ⟨0x400260, 0x400272, [0x400446, 0x405d69]⟩,
    ⟨0x400220, 0x400234, [0x4004c7, 0x403a64]⟩,
    ⟨0x400220, 0x400234, [0x4004c7, 0x4057d6]⟩,
    ⟨0x400220, 0x400234, [0x4004c7, 0x405d69]⟩,
    ⟨0x405e70, 0x405ffb, [0x406073, 0x402f84]⟩,
    ⟨0x405e70, 0x405ffb, [0x406073, 0x403005]⟩,
    ⟨0x405e70, 0x405ffb, [0x4062bd, 0x402f52]⟩,
    ⟨0x405e70, 0x405ffb, [0x4062bd, 0x402fd3]⟩,
    ⟨0x405e70, 0x405ffb, [0x406320, 0x40304d]⟩,
    ⟨0x406410, 0x406516, [0x4063c6, 0x402df9]⟩,
    ⟨0x406410, 0x406516, [0x4063c6, 0x402e47]⟩,
    ⟨0x406410, 0x406516, [0x4063c6, 0x402e89]⟩,
    ⟨0x4067f0, 0x40681e, [0x4063f0, 0x402df9]⟩,
    ⟨0x4067f0, 0x40681e, [0x4063f0, 0x402e47]⟩,
    ⟨0x4067f0, 0x40681e, [0x4063f0, 0x402e89]⟩,
    ⟨0x406410, 0x406516, [0x406536, 0x402e68]⟩,
    ⟨0x406410, 0x406516, [0x406536, 0x402eab]⟩,
    ⟨0x4067f0, 0x40681e, [0x406560, 0x402e68]⟩,
    ⟨0x4067f0, 0x40681e, [0x406560, 0x402eab]⟩,
    ⟨0x406820, 0x40698e, [0x406789, 0x4031bd]⟩,
    ⟨0x406010, 0x40604a, [0x405f35, 0x406073, 0x402f84]⟩,
    ⟨0x406010, 0x40604a, [0x405f35, 0x406073, 0x403005]⟩,
    ⟨0x406010, 0x40604a, [0x405f35, 0x4062bd, 0x402f52]⟩,
    ⟨0x406010, 0x40604a, [0x405f35, 0x4062bd, 0x402fd3]⟩,
    ⟨0x406010, 0x40604a, [0x405f35, 0x406320, 0x40304d]⟩,
    ⟨0x406010, 0x40604a, [0x405f6f, 0x406073, 0x402f84]⟩,
    ⟨0x406010, 0x40604a, [0x405f6f, 0x406073, 0x403005]⟩,
    ⟨0x406010, 0x40604a, [0x405f6f, 0x4062bd, 0x402f52]⟩,
    ⟨0x406010, 0x40604a, [0x405f6f, 0x4062bd, 0x402fd3]⟩,
    ⟨0x406010, 0x40604a, [0x405f6f, 0x406320, 0x40304d]⟩,
    ⟨0x406010, 0x40604a, [0x405fa8, 0x406073, 0x402f84]⟩,
    ⟨0x406010, 0x40604a, [0x405fa8, 0x406073, 0x403005]⟩,
    ⟨0x406010, 0x40604a, [0x405fa8, 0x4062bd, 0x402f52]⟩,
    ⟨0x406010, 0x40604a, [0x405fa8, 0x4062bd, 0x402fd3]⟩,
    ⟨0x406010, 0x40604a, [0x405fa8, 0x406320, 0x40304d]⟩
  ]
  bytes := [(0x44e030, 0x44e038)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem killWordRow_closed : killWordRow.closed = true := by kept_closed killWordRow

/-- The boot store of the kill offset. -/
theorem killWord_store {h s w i u es} (inv : Invariant installed h s w) (on : Control.selected s)
    (pc : s.RIP.toNat = 0x400b0a) (step : Engine.step P s (.run i) = .next u es) :
    memLoad u.external 0x44e030 64 = 499700 ∧ Control.selected u := by
  obtain ⟨row, ext⟩ := Census.F400980P0.row400b0a.step inv.endpoint.refined.machine on
    (BitVec.eq_of_toNat_eq pc) step
  refine ⟨row.writes, ?_⟩
  unfold Control.selected; rw [ext]; exact on

/-- The kill offset at its load: CONFIG+0x28 = 0x44e030 holds 499700. -/
theorem killWord_at_src (spill : OutputSpill) {h : List Edge} {s : KernelState} {w : Cursor}
    (inv : Invariant installed h s w) (src : SourceFacts h s) (sel : Control.selected s)
    (pc : s.RIP = 0x4036b3) :
    memLoad s.external 0x44e030 64 = 499700 :=
  configWord_of_row_src killWordRow killWordRow_closed rfl rfl rfl rfl
    (fun a ⟨p, mem, lo, hi⟩ => by
      simp only [killWordRow, List.mem_cons, List.mem_nil_iff, or_false] at mem
      subst mem; dsimp only at lo hi; omega)
    (by simp [killWordRow]) (by decide) (by decide) killWord_store spill inv src sel
    ⟨⟨0x40133a, 0x40443f, []⟩, by simp [killWordRow], by show 0x40133a ≤ s.RIP.toNat; rw [pc]; decide,
      by show s.RIP.toNat ≤ 0x40443f; rw [pc]; decide, List.nil_prefix⟩

end ProvableZdr.Gate.Proof.Sub.ExecIsolation.ConfigWord
