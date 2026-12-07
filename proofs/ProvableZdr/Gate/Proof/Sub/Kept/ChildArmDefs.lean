import ProvableZdr.Gate.Proof.Invariant

/-! # The child arm of the fork, as a premise

After the fork wrapper returns (`0x4037aa test rax,rax`, `0x4037ad js`), `0x4037b3 je 0x404444`
enters the child arm: the child's descriptor setup from `0x404444` to its `execve` and the
`pause` loop at `0x405df0`. Only the child takes it; PID 1's fork result is non-zero.

`ChildArmOff` says PID 1 is never selected at a PC of the child arm (the call sites into the
child-only wrappers included). It is stated here, with nothing but the gate invariant, so that
the PID-1 table's own step (`Pid1Prov.incomingStep`) can take it as a premise: the proof
(`Sub.Kept.childArm_off`, `Sub/Kept/ChildArm.lean`) uses the kept-row engine, which imports the
table's step. -/

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser

namespace Sub.Kept

/-- The PC intervals `[lo, hi]` of the child arm at the dispatcher's own frame. -/
def childArmRanges : List (Nat × Nat) :=
  [(0x404444, 0x4046b6), (0x405d3e, 0x405d46), (0x405d8b, 0x405d98), (0x405da9, 0x405dd6),
    (0x405df0, 0x405df5)]

/-- The PC is in the child arm. -/
def childArmPC (pc : Nat) : Bool :=
  childArmRanges.any fun r => decide (r.1 ≤ pc) && decide (pc ≤ r.2)

/-- PID 1 is never selected in the child arm. Proved as `Sub.Kept.childArm_off`. -/
def ChildArmOff : Prop :=
  ∀ {h s w}, Invariant installed h s w → Control.selected s → childArmPC s.RIP.toNat = true → False

end Sub.Kept
end ProvableZdr.Gate.Proof
