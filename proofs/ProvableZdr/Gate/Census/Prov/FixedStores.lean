import ProvableZdr.Gate.Census.Prov.Facts
import ProvableZdr.Gate.Proof.WriteCensus.All

namespace ProvableZdr.Gate.Proof.Census.Prov
open Spec Spec.Gate LinuxUser LinuxUser.Machine WriteCensus

/-- The phase locals and the four sized ELF objects written by fixed-address
stores. Ends are exclusive. The local frame ends before the callee saves. -/
inductive FixedObject where
  | phaseLocals | child | active | config | session
  deriving DecidableEq, Repr

def FixedObject.bounds : FixedObject → Nat × Nat
  | .phaseLocals => (Control.phaseSP, 0x447fc8)
  | .child => (0x44e000, 0x44e001)
  | .active => (0x44e001, 0x44e002)
  | .config => (0x44e008, 0x44e040)
  | .session => (0x44e040, 0x554728)

def FixedObject.objectBound (obj : FixedObject) : ObjectBound :=
  let base := if obj = .phaseLocals then Base.phase else Base.constant obj.bounds.1
  ⟨⟨base, 0⟩, obj.bounds.2 - obj.bounds.1⟩

def fixedObjects : List FixedObject := [.phaseLocals, .child, .active, .config, .session]

def FixedObject.fits (obj : FixedObject) (a w : Nat) : Bool :=
  decide (obj.bounds.1 ≤ a ∧ a + w ≤ obj.bounds.2 ∧ 0 < w ∧ obj.bounds.2 ≤ 2^64)

def fixedRows : List (Nat × Nat × Nat) :=
  WriteCensus.All.allEntries.filterMap fun p => match p.2 with
    | .const a n => some (p.1.toNat, a.toNat, n)
    | _ => none

end ProvableZdr.Gate.Proof.Census.Prov
