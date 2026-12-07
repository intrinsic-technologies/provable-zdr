import ProvableZdr.Gate.Proof.Sub.SealSite.DeadlineArithmeticPath

namespace ProvableZdr.Gate.Proof.Sub.SealSite.DeadlineProof
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs X86 X86.Helpers X86Proofs CryptoBridge
open CallSetup Census Census.Prov Sub.Kept Plain
abbrev word (n : Nat) := BitVec.ofNat 64 n
abbrev high (n : Nat) := highProduct (word n)
abbrev seconds (n : Nat) := word (n / 1000000000)
abbrev nanos (n : Nat) := word (n % 1000000000)

theorem mulSeconds (n : Nat) (bound : n < 2^63) :
    BitVec.ofInt 64 ((seconds n).toInt * 1000000000) = word (n / 1000000000 * 1000000000) := by
  let q := n / 1000000000
  have small : q < 2^63 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) bound
  have unsigned : (BitVec.ofNat 64 q).toNat = q := Nat.mod_eq_of_lt (by omega)
  have pos := (privconst% ProvableZdr.Gate.Proof.Sub.ExecIsolation.KillSrc.SleepTimespec
    ProvableZdr.Gate.Proof.Sub.ExecIsolation.SleepTimespecProof.positive) (BitVec.ofNat 64 q) (by rw [unsigned]; exact small)
  change BitVec.ofInt 64 ((BitVec.ofNat 64 q).toInt * 1000000000) = BitVec.ofNat 64 (q*1000000000)
  rw [pos,unsigned,show (q : Int)*1000000000 = ((q*1000000000 : Nat) : Int) by simp]
  exact BitVec.ofInt_natCast 64 _

theorem difference (n : Nat) (bound : n < 2^63) :
    word n - word (n / 1000000000 * 1000000000) = nanos n := by
  let b := 1000000000
  have lower : n / b * b ≤ n := Nat.div_mul_le_self _ _
  have eq : n % b + n / b * b = n := by simpa only [Nat.mul_comm] using Nat.mod_add_div n b
  change BitVec.ofNat 64 n - BitVec.ofNat 64 (n/b*b) = BitVec.ofNat 64 (n%b)
  rw [BitVec.ofNat_sub_ofNat_of_le _ _ (by omega) lower,show n - n/b*b = n%b by omega]

end ProvableZdr.Gate.Proof.Sub.SealSite.DeadlineProof
