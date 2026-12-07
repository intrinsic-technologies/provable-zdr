import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.Registers.Program

namespace ProvableZdr.Gate.CryptoBridge.P256Body.EcdhRegisters.RadixDigits
open X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs Proof.Crypto
open Sec1.Coordinate (Area Facts Point keepReg)
open InverseWalk (Address Window ScalarRow)
attribute [local instance] bodyBindings

abbrev layout : Layout := ⟨136,32,0,65⟩

def point (k : Nat) (pc : BitVec 64) : Point :=
  ⟨pc,.none,[((.reg 4),(.relative .stack 40)),((.reg 1),(.literal (BitVec.ofNat 64 (2*k+2))))]⟩

theorem factsOf {s r : RamState} {k : Nat} {pc : BitVec 64} (sp : stackPtr r = stackPtr s-120)
    (index : r.regValue .rcx = BitVec.ofNat 64 (2*k+2)) : (point k pc).facts.Hold s r := by
  intro f h
  simp only [point,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl
  · change stackPtr r = stackPtr s-160#64+40#64
    rw [sp]; simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]; rfl
  · exact index

theorem indexedOperand {k : Nat} {pc : BitVec 64} {win : Window} {disp : Nat} (bound : k < 32)
    (small : disp ≤ 8) (width : win.bytes = 1) (write : win.kind = .write → Area.stack.writes = true)
    (noret : win.kind ≠ .ret)
    (address : ∀ r : RamState, win.addr.eval r = stackPtr r + (r.regValue .rcx + BitVec.ofNat 64 disp)) :
    OperandAt layout (point k pc) win := by
  apply OperandAt.region .stack (40+(2*k+2)+disp) _ write
  · intro s r old
    have sp : stackPtr r = Area.stack.base s+40#64 := old _ (List.mem_cons_self ..)
    have idx : r.regValue .rcx = BitVec.ofNat 64 (2*k+2) := old _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    rw [address,sp,idx]
    simp only [BitVec.ofNat_add,BitVec.add_assoc,BitVec.ofNat_eq_ofNat]
  · intro bad; cases noret bad
  · rw [width]
    change 0 < 1 ∧ 24 ≤ 40+(2*k+2)+disp ∧ 40+(2*k+2)+disp+1 ≤ 168
    omega

theorem digitRow {k pc next win eff} (row : ScalarRow table pc win .none .none eff)
    (operand : OperandAt layout (point k pc) win) (rip : ∀ r, (eff r).rip = next)
    (stable : ∀ r, .reg 4 ∉ (eff r).components ∧ .reg 1 ∉ (eff r).components) :
    Checked layout (point k pc) (point k next) := by
  apply Checked.row row operand
  intro s r t old held
  refine ⟨held.rip.trans (rip r),?_,fun _ h => h⟩
  intro f member
  change f ∈ [_,_] at member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl
  · exact (keepReg held (stable r).1).trans (old _ (List.mem_cons_self ..))
  · exact (keepReg held (stable r).2).trans (old _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))

end ProvableZdr.Gate.CryptoBridge.P256Body.EcdhRegisters.RadixDigits
