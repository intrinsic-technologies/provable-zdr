import ProvableZdr.Llama2c.Compute.Forward.Rope.Position
import ProvableZdr.Llama2c.Compute.Forward.Rope.Powf.Table

namespace ProvableZdr.Llama2c.Compute.Forward.Rope.Angle
open X86Proofs

/-- The actual low product lane of MULSS, with the sign bit discarded as in sincosf. -/
def magnitude (reciprocal pos : BitVec 32) : Nat :=
  (movdSpec 32 32 (mulsSpec 32 0x1f80 (movsLoadSpec 32 reciprocal) pos) &&& (0x7fffffff : BitVec 32)).toNat

def PositionRange (j : Nat) : Prop :=
  (List.range 512).all (fun p => magnitude (Powf.Table.reciprocal j) (positionBits p) ≤ 0x4dc90fda) = true

theorem fromRange {j p : Nat} (h : PositionRange j) (hp : p < 512) :
    magnitude (Powf.Table.reciprocal j) (positionBits p) ≤ 0x4dc90fda :=
  of_decide_eq_true (List.all_eq_true.mp h p (List.mem_range.mpr hp))

end ProvableZdr.Llama2c.Compute.Forward.Rope.Angle
