import ProvableZdr.Gate.Census.Prov.FixedStores
import ProvableZdr.Gate.Census.Prov.WrapperTable
import ProvableZdr.Gate.Proof.WriteCensus.Rows.W4011a0P10

namespace ProvableZdr.Gate.Proof.Census.Prov
open Spec Spec.Gate LinuxUser LinuxUser.Machine X86.Syntax WriteCensus

/-- The four session-object writes at the control-flow join. The offsets and
widths come from the existing instruction write census. -/
def sessionStores : List Nat := [0x403a81,0x403a88,0x403a99,0x403aaa]

def sessionKind (pc : Nat) : Option WriteKind :=
  (WriteCensus.W4011a0P10.entries.find? (fun p => p.1.toNat == pc)).map Prod.snd

private def inSession (pc : Nat) : Bool :=
  match sessionKind pc with
  | some (.regDisp r d w) => decide (r.val = 3 ∧ 0 < w ∧
      d.toNat + w ≤ FixedObject.session.objectBound.capacity)
  | _ => false

private theorem checked : sessionStores.all inSession = true := by decide +kernel

/-- A nonwrapping RBX displacement fits the session object whenever its
last byte lies below the measured object end. -/
theorem sessionDispCovers {h s ctx} {d : BitVec 64} {w : Nat}
    (fits : d.toNat + w ≤ FixedObject.session.objectBound.capacity)
    (base : ctx.get .rbx = BitVec.ofNat 64 FixedObject.session.bounds.1) :
    FixedObject.session.objectBound.Covers (.regDisp 3 d w) h s ctx := by
  refine ⟨FixedObject.session.bounds.1, ⟨_, rfl, rfl⟩, by decide, ?_⟩
  intro byte write
  obtain ⟨j, small, rfl⟩ := write
  change _ ≤ ((ctx.get .rbx) + d + BitVec.ofNat 64 j).toNat ∧
    ((ctx.get .rbx) + d + BitVec.ofNat 64 j).toNat < _
  rw [base]
  change d.toNat + w ≤ 0x1066e8 at fits
  have exactAddr : ((0x44e040 : BitVec 64) + d + BitVec.ofNat 64 j).toNat = 0x44e040+d.toNat+j := by
    rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat,
      show (0x44e040 : BitVec 64).toNat = 0x44e040 from rfl]
    rw [Nat.mod_eq_of_lt (show 0x44e040 + d.toNat < 2^64 by omega),
      Nat.mod_eq_of_lt (show j < 2^64 by omega), Nat.mod_eq_of_lt (by omega)]
  change 0x44e040 ≤ ((0x44e040 : BitVec 64) + d + BitVec.ofNat 64 j).toNat ∧
    ((0x44e040 : BitVec 64) + d + BitVec.ofNat 64 j).toNat < 0x554728
  rw [exactAddr]
  omega

theorem sessionCovers {pc wk h s ctx} (site : pc ∈ sessionStores) (kind : sessionKind pc = some wk)
    (base : ctx.get .rbx = BitVec.ofNat 64 FixedObject.session.bounds.1) :
    FixedObject.session.objectBound.Covers wk h s ctx := by
  have good := List.all_eq_true.mp checked pc site
  simp only [inSession, kind] at good
  cases wk <;> try contradiction
  case regDisp r d w =>
    obtain ⟨reg, _, fits⟩ := of_decide_eq_true good
    obtain rfl : r = (3 : Fin 16) := Fin.ext reg
    exact sessionDispCovers fits base

def sessionBlock : List Nat := [0x403a81,0x403a88,0x403a8f,0x403a99,0x403aa0,0x403aa7,0x403aaa]

def sessionCase (pc : Nat) : Case := {
  values := [exactValue .rbx FixedObject.session.bounds.1]
  stores := if pc ∈ sessionStores then (sessionKind pc).toList.map (fun wk => (wk, FixedObject.session.objectBound))
            else [] }

theorem sessionCase_iff {pc h s ctx} :
    (sessionCase pc).Holds h s ctx ↔ ctx.get .rbx = BitVec.ofNat 64 FixedObject.session.bounds.1 := by
  constructor
  · intro facts
    apply BitVec.toNat_inj.mp
    exact exactValue_iff.mp (facts.1 _ List.mem_cons_self)
  · intro base
    refine ⟨?_, ?_, by simp [sessionCase]⟩
    · intro f mem
      obtain rfl := List.mem_singleton.mp mem
      apply exactValue_iff.mpr
      rw [base]; rfl
    · intro pair mem
      by_cases stores : pc ∈ sessionStores
      · cases eq : sessionKind pc with
        | none => simp [sessionCase, stores, eq] at mem
        | some wk =>
          simp only [sessionCase, stores, ite_true, eq, Option.toList_some, List.map_cons,
            List.map_nil, List.mem_singleton] at mem
          subst pair
          exact sessionCovers stores eq base
      · simp [sessionCase, stores] at mem

end ProvableZdr.Gate.Proof.Census.Prov
