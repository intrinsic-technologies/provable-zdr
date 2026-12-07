import ProvableZdr.Gate.CryptoBridge.AesGcm.RepeatWrites
import ProvableZdr.Gate.CryptoBridge.AesGcm.LiftedInstruction

namespace ProvableZdr.Gate.CryptoBridge.AesGcm
open X86 X86.Machine X86.UserProcess _root_.X86Proofs _root_.AesGcm.CFG
open _root_.AesGcm.CFG.CFG _root_.AesGcm.CFG.Lift
open _root_.AesGcm.Proofs.Machine.LIR

/-- The effect expected at an instruction in the lifted CFG. A REP operation
evaluates its whole transfer. Each other operation uses the frozen row directly. -/
noncomputable def liftedEffect? (pc : BitVec 64) : Option (RamState → Effect) :=
  match repeatSites.lookup pc.toNat with
  | some op => some (op.aggregate pc)
  | none => (AesGcmBody.table.lookup pc.toNat).map (·.ramEffect)

def OperationEffect : {n : Nat} → Op n → Prop
  | _, .exec pc _ effect _ => liftedEffect? pc = some effect
  | _, _ => True

def BlockEffects : {n : Nat} → Block Op Label signature Reg.count n → Prop
  | _, .terminate _ => True
  | _, .letOp op _ tail =>
    match op with
    | .exec pc _ effect _ => liftedEffect? pc = some effect ∧ BlockEffects tail
    | _ => BlockEffects tail

/-- A reached operation inherits the effect check of its enclosing block,
independently of its register map or caller continuation. -/
theorem BlockEffects.atOperation {code n} {b : Block Op Label signature Reg.count n}
    {arity} {op : Op arity} {args localMem start mem} (checked : BlockEffects b)
    (atOp : AtOperation code op args localMem b start mem) : OperationEffect op := by
  induction atOp with
  | head instruction => cases instruction <;> first | trivial | exact checked.1
  | @next _ _ _ _ _ _ hd _ _ _ _ _ _ _ _ ih =>
    apply ih
    cases hd <;> first | exact checked | exact checked.2

theorem liftedEffect_ordinary {pc e} (same : liftedEffect? pc = some e)
    (ordinary : repeatSites.lookup pc.toNat = none) :
    ∃ row, AesGcmBody.table.lookup pc.toNat = some row ∧ row.ramEffect = e := by
  simp only [liftedEffect?, ordinary] at same
  cases h : AesGcmBody.table.lookup pc.toNat with
  | none => rw [h] at same; contradiction
  | some row => rw [h] at same; exact ⟨row, rfl, Option.some.inj same⟩

end ProvableZdr.Gate.CryptoBridge.AesGcm
