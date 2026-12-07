import ProvableZdr.Gate.Proof.Crypto.Hkdf.HashRows
import ProvableZdr.Gate.Proof.Crypto.Hkdf.Move
import ProvableZdr.Gate.CryptoBridge.Walk.RegisterEffect
import ProvableZdr.Gate.CryptoBridge.Walk.ScalarLoad

namespace ProvableZdr.Gate.Proof.Crypto.HkdfRows
open X86 X86.Machine X86.UserProcess X86Proofs CryptoBridge LinuxUser
attribute [local instance] bodyBindings

inductive HashSetup where | expandInner | expandOuter | extractInner | extractOuter

def HashSetup.rows : HashSetup → List _root_.Crypto.BlockRow
  | .expandInner => Hkdf.Proofs.ExpandFromPrk.innerRows
  | .expandOuter => Hkdf.Proofs.ExpandFromPrk.outerRows
  | .extractInner => Hkdf.Proofs.Standard.Initialization.innerRows
  | .extractOuter => Hkdf.Proofs.Standard.Initialization.outerRows

private def hashLoads : List ScalarLoad :=
  [⟨0x2000129a, 7, .rip 0xfffc57, 64, 13⟩,
   ⟨0x200012a6, 7, .rip 0xfffc43, 64, 5⟩,
   ⟨0x200012b2, 7, .rip 0xfffc2f, 64, 3⟩,
   ⟨0x200012be, 7, .rip 0xfffc1b, 64, 14⟩,
   ⟨0x200014be, 7, .rip 0xfffa33, 64, 3⟩,
   ⟨0x200014ca, 7, .rip 0xfffa1f, 64, 14⟩,
   ⟨0x200014d6, 7, .rip 0xfffa0b, 64, 12⟩,
   ⟨0x200014e2, 7, .rip 0xfff9f7, 64, 13⟩]

private def hashRegs : List (BitVec 64 × BitVec 64) :=
  [(0x200012d3, 0x200012d8),
   (0x200012d8, 0x200012e0),
   (0x200012e0, 0x200012e5),
   (0x20001337, 0x2000133c),
   (0x2000133c, 0x20001344),
   (0x20001344, 0x20001349),
   (0x200014f7, 0x200014fc),
   (0x200014fc, 0x20001501),
   (0x20001501, 0x20001506),
   (0x2000154b, 0x20001550),
   (0x20001550, 0x20001555),
   (0x20001555, 0x2000155a)]

private theorem hashLoad {x} (member : x ∈ hashLoads) :
    x.Registered HkdfBody.table ∧ ∀ r : RamState, 0x3000 ≤ (x.addr r).toNat := by
  simp only [hashLoads,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals exact ⟨ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl,fun _ => of_decide_eq_true rfl⟩

private theorem hashReg {pc next} (member : (pc,next) ∈ hashRegs) :
    RegisterEffect.Registered HkdfBody.table pc next .keep := by
  simp only [hashRegs,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at member
  rcases member with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  all_goals check_register_row

def SetupRowsCovered {text} (table : BodyTable text) (sites : List _root_.Crypto.BlockRow) : Prop :=
  ∀ pc ∈ sites.map _root_.Crypto.BlockRow.pc,
    (∃ (x : ScalarStore) (val : StoreSource x.bits), x.Registered table ∧ pc = x.pc ∧ x.op = .move val) ∨
    (∃ x : ScalarLoad, x.Registered table ∧ pc = x.pc ∧ ∀ r : RamState, 0x3000 ≤ (x.addr r).toNat) ∨
    (∃ next, RegisterEffect.Registered table pc next .keep)

abbrev HashSetup.Covered {text} (table : BodyTable text) (kind : HashSetup) := SetupRowsCovered table kind.rows

theorem HashSetup.covered (kind : HashSetup) : kind.Covered HkdfBody.table := by
  intro pc member
  have allRows : (kind.rows.map _root_.Crypto.BlockRow.pc).all (fun p => decide
      (moveAt p = true ∨ p ∈ hashLoads.map (·.pc) ∨ p ∈ hashRegs.map Prod.fst)) = true := by
    cases kind <;> decide +kernel
  rcases of_decide_eq_true (List.all_eq_true.mp allRows pc member) with store | load | reg
  · exact .inl (registeredMove store)
  · obtain ⟨x,inside,rfl⟩ := List.mem_map.mp load
    obtain ⟨checked,floor⟩ := hashLoad inside
    exact .inr (.inl ⟨x,checked,rfl,floor⟩)
  · obtain ⟨⟨pc,next⟩,inside,rfl⟩ := List.mem_map.mp reg
    exact .inr (.inr ⟨next,hashReg inside⟩)

end ProvableZdr.Gate.Proof.Crypto.HkdfRows
