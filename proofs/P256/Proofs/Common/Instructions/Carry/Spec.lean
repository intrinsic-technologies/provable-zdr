import X86Proofs.Instructions.Add.Operation
import X86Proofs.Instructions.Sub.Operation

set_option autoImplicit false

namespace P256.Proofs.Common.Instructions.Carry

open X86 X86.Helpers X86Proofs

def adcSpec {n : Nat} (x y : BitVec n) (c : BitVec 1) : BitVec n × StatusFlags :=
  let u : Int := x.toNat + y.toNat + c.toNat
  let r := BitVec.ofInt n u
  (r, { OF := decide (r.toInt ≠ x.toInt + y.toInt + c.toNat),
        CF := decide ((r.toNat : Int) ≠ u),
        SF := r.msb, ZF := r == 0, PF := evenParity (r.extractLsb' 0 8),
        AF := decide (((BitVec.ofInt 4 u).toNat : Int) ≠
          (x.extractLsb' 0 4).toNat + (y.extractLsb' 0 4).toNat + c.toNat) })

def sbbSpec {n : Nat} (x y : BitVec n) (c : BitVec 1) : BitVec n × StatusFlags :=
  let u : Int := x.toNat - (y.toNat + c.toNat)
  let r := BitVec.ofInt n u
  (r, { OF := decide (r.toInt ≠ x.toInt - (y.toInt + c.toNat)),
        CF := decide ((r.toNat : Int) ≠ u),
        SF := r.msb, ZF := r == 0, PF := evenParity (r.extractLsb' 0 8),
        AF := decide (((BitVec.ofInt 4 u).toNat : Int) ≠
          (x.extractLsb' 0 4).toNat - ((y.extractLsb' 0 4).toNat + c.toNat)) })

theorem adcSpec_result {n : Nat} (x y : BitVec n) (c : BitVec 1) :
    (adcSpec x y c).1 = x + y + c.setWidth n := by
  simp [adcSpec, BitVec.ofInt_add, BitVec.ofInt_natCast]

theorem sbbSpec_result {n : Nat} (x y : BitVec n) (c : BitVec 1) :
    (sbbSpec x y c).1 = x - y - c.setWidth n := by
  simp only [sbbSpec, Int.sub_eq_add_neg, Int.neg_add, BitVec.ofInt_add,
    BitVec.ofInt_neg, BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq,
    BitVec.sub_eq_add_neg, BitVec.add_assoc]

end P256.Proofs.Common.Instructions.Carry
