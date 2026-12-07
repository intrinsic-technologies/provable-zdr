import ProvableZdr.Gate.Proof.Sub.Pid1Stack.PanicRsp
import ProvableZdr.Gate.Proof.WriteCensus.All
import ProvableZdr.Gate.Census.Prov.PointerData
import ProvableZdr.Gate.Census.Prov.Table
import ProvableZdr.Gate.Census.StackAligned

/-! # Which writes miss PID 1's protected bytes

Every write row of the WRITE census (`WriteCensus.All.allEntries`) has a byte window. The window
must miss every live return slot and, while `gate_phase`'s frame is live, its save area
`[0x447fd0, 0x447ff8)`: the saved `%r12`, `%r13`, `%r14`, `%r15` and `%rbp`, in address order.
* A slot is missed context-free when no CALL row's push slot can meet the window (`slotFree`),
  or by the top-slot chain when the window lies below the top slot (`belowTop`).
* The save area is missed when the window avoids it (`r12Free`), or when the chain puts every
  slot above `0x447ff8` (`noPhase`). Inside the prologue (`phaseProPCs`, the five pushes that
  fill it) it is not protected.
* Pointer stores (`Census.Prov.pointerStoreAt`, the table) take their windows from the
  table objects: a constant, `gate_phase`'s frame (`phaseSP = 0x4479d0`), or the caller's `RSP`
  at the top frame's CALL (`callerOk`: below the caller's next slot). -/

namespace ProvableZdr.Gate.Proof.Sub.Pid1Stack
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs CallSetup Census WriteCensus

/-- The PCs of the census CALL rows. -/
def callRowPCs : List Nat :=
  Census.All.allEntries.filterMap fun p => match p.2 with
    | .ord (.callPush _) _ => some p.1.toNat
    | _ => none

/-- No CALL row's push slot `[RSP - 8, RSP)` meets `[lo, hi)`. -/
def slotFree (lo hi : Nat) : Bool :=
  callRowPCs.all fun c => (rspCands c).all fun v => decide (v.2 ≤ lo) || decide (hi + 8 ≤ v.1)

/-- `[·, hi)` lies below the top slot at `pc` (or no frame is live). -/
def belowTop (pc hi : Nat) : Bool :=
  match topSpec pc with
  | .empty => true
  | .offs ds => ds.all fun d => decide (hi ≤ (rspIn pc).1 + d)
  | .free => false

/-- Every live slot at `pc` lies above `gate_phase`'s slot `0x447ff8`. -/
def noPhase (pc : Nat) : Bool :=
  match topSpec pc with
  | .empty => true
  | .offs ds => ds.all fun d => decide (0x447ff8 < (rspIn pc).1 + d)
  | .free => false

/-- `[lo, hi)` misses `gate_phase`'s save area `[0x447fd0, 0x447ff8)`. The name is from the
time when only the `%r12` slot `[0x447fd0, 0x447fd8)` was protected. -/
def r12Free (lo hi : Nat) : Bool := decide (hi ≤ 0x447fd0) || decide (0x447ff8 ≤ lo)

def isPhasePro (pc : Nat) : Bool := phaseProPCs.any fun p => p.toNat == pc

/-- An absolute window `[lo, hi)` at `pc`. -/
def absOk (pc lo hi : Nat) : Bool :=
  decide (hi < 2 ^ 64) && (slotFree lo hi || belowTop pc hi) && (r12Free lo hi || noPhase pc)

/-- `[RSP_c + k, RSP_c + k + cap)` lies below the next slot under the top frame of CALL `c`. -/
def callerOk (c k cap : Nat) : Bool :=
  match topSpec c with
  | .empty => true
  | .offs ds => ds.all fun d => decide (k + cap ≤ d)
  | .free => false

/-- One table object written at `pc`. -/
def objOk (pc : Nat) (o : Prov.ObjectBound) : Bool :=
  let cap := o.capacity
  let off := o.start.offset
  decide (0 ≤ off) &&
  match o.start.base with
  | .constant a => absOk pc (a + off.toNat) (a + off.toNat + cap)
  | .phase => absOk pc (Control.phaseSP + off.toNat) (Control.phaseSP + off.toNat + cap)
  | .argument 0 c .rsp =>
    callerOk c off.toNat cap && decide ((rspIn c).2 + off.toNat + cap < 2 ^ 64) &&
      (r12Free ((rspIn c).1 + off.toNat) ((rspIn c).2 + off.toNat + cap) || noPhase pc)
  | _ => false

/-- An `RSP`-relative window `[RSP + disp, RSP + disp + w)` below the top slot. -/
def relOk (pc disp w : Nat) : Bool :=
  decide (disp < 2 ^ 63) && decide ((rspIn pc).2 + disp + w < 2 ^ 64) &&
    (match topSpec pc with
     | .empty => true
     | .offs ds => ds.all fun d => decide (disp + w ≤ d)
     | .free => false) &&
    (r12Free ((rspIn pc).1 + disp) ((rspIn pc).2 + disp + w) || noPhase pc || isPhasePro pc)

/-- The store objects of the main-proof table (`Census.Prov.casesAt`) bound the write. -/
def tableOk (pc : Nat) (wk : WriteKind) : Bool :=
  (Prov.casesAt pc).all fun c => c.stores.any fun p => p.1 == wk && objOk pc p.2

/-- A write that is not a table pointer store. -/
def kindOk (pc : Nat) : WriteKind → Bool
  | .none => true
  | .const a w => absOk pc a.toNat (a.toNat + w)
  | .push | .call _ =>
    decide (8 ≤ (rspIn pc).1) && (topSpec pc != .free) &&
      ((rspCands pc).all (fun v => r12Free (v.1 - 8) v.2) || noPhase pc || isPhasePro pc)
  | .regDisp r disp w => r.val == 4 && relOk pc disp.toNat w
  | _ => false

/-- One write row. -/
def keepRowOk (p : BitVec 64 × WriteKind) : Bool :=
  match Census.Prov.pointerStoreAt p.1.toNat with
  | some site => decide (p.1.toNat ∈ Census.Prov.pointerStorePCs) &&
    site.alternatives.all fun alt => objOk p.1.toNat alt.object
  | none => kindOk p.1.toNat p.2 || tableOk p.1.toNat p.2

set_option maxRecDepth 65536 in
/-- The store census: every write row of the gate misses the live return slots and, outside
`gate_phase`'s prologue, all 40 bytes of its save area. -/
theorem allEntries_keepOk : WriteCensus.All.allEntries.all keepRowOk = true := by
  decide +kernel

end ProvableZdr.Gate.Proof.Sub.Pid1Stack
