import ProvableZdr.Gate.Proof.Sub.Kept.BodyLengthSrc
import ProvableZdr.Gate.Proof.Sub.Kept.OfInv

/-! # The request body length in `%r14`

`gate_main` reads the request length into `%r14` and bounds it before it uses it: `bswap r14d` at
`0x400bc4` (so `r14 < 2^32`), then `cmp r14d,0x3001; jb 0x400cca` at `0x400c09`/`0x400c10` or
`cmp r14d,0x100011; jae 0x401174` at `0x400cbd`/`0x400cc4`. Both branches into `0x400cca` leave
`r14 ≤ 0x100010`. `record_phase` calls `gate_phase`, which saves `%r14` with `push r14` at
`0x4011a3` in `[0x447fe0, 0x447fe8)` and restores it with `pop r14` at `0x4057f0`.

Three rows (`R14Rows.lean`) carry this: `r14Wide` (`r14 < 2^32`, anchors bswap and pop), `r14Bound`
(`r14 ≤ 0x100010`, anchors the two jcc and pop) and `phaseR14Slot` (the save slot, anchor push).
Neither r14 row contains `0x401174` or `0x400c16`, so the stay clause of the row fixes the branch
direction at the jcc anchor. At a pop anchor the slot row gives the push, whose source is again on
the r14 rows, one push earlier: the bound follows by induction on the history length.

One premise stays explicit, `PhaseSaveApart`: the kernel writes and crypto outputs of the calls
made inside `gate_phase` miss the save slot. `ProtByte` does not cover it (it covers the return
slots and the `r12` word at `0x447fd0`); the record-batch proposal to widen `ProtByte` to the whole
save area discharges it. -/

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserPrelude LinuxUserProofs LinuxUserProofs.Bridge X86Proofs
open CallSetup Census Census.Prov

namespace Sub.Kept

private theorem saved_of_apart (apart : PhaseSaveApart) : PhaseR14SlotSrc :=
  fun inv sf => Row.holds_src phaseR14Slot phaseR14Slot_closed (by simp [phaseR14Slot]) apart
    (by simp [phaseR14Slot]) inv sf

theorem r14_le_of_bound (apart : PhaseSaveApart) {h s w}
    (inv : Invariant installed h s w) (sel : Control.selected s)
    (on : ∃ p ∈ r14Bound.live, onSpan h (ThreadContext.capture s) p) :
    (s.regValue .r14).toNat ≤ 0x100010 :=
  r14_le_of_bound_src (saved_of_apart apart) inv inv.sourceFacts sel on

theorem bodyLength_at_400dca (apart : PhaseSaveApart) :
    ∀ {h s w}, Invariant installed h s w → Control.selected s → s.RIP = 0x400dca →
      (s.regValue .r14).toNat ≤ 0x100010 :=
  fun inv => bodyLength_at_400dca_src (saved_of_apart apart) inv inv.sourceFacts

theorem scrubLength (apart : PhaseSaveApart) :
    ∀ {h s w}, Invariant installed h s w → Control.selected s → s.RIP = 0x4010ef →
      (s.regValue .r14).toNat ≤ 0x100010 :=
  fun inv => scrubLength_src (saved_of_apart apart) inv inv.sourceFacts

end Sub.Kept
end ProvableZdr.Gate.Proof
