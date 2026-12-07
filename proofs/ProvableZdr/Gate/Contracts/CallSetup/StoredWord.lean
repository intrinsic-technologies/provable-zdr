import ProvableZdr.Gate.Contracts.CallSetup.KeySlices
import X86Proofs.Step.Memory

namespace ProvableZdr.Gate.Proof.CallSetup
open Spec Spec.Gate Crypto LinuxUser LinuxUserProofs X86 X86Proofs

/-- The bytewise store observation exposed by receive's measured CALL blocks. -/
def StoredWord (s : KernelState) (a n : Nat) : Prop :=
  ∀ j < 8, Control.gateByte s (a+j) = some (storedByte (BitVec.ofNat 64 n) j)

theorem StoredWord.frame {h s w a n} (seen : StoredWord s a n)
    (inv : Invariant installed h s w) (active : Control.selected s) (small : n < 2^64) :
    Control.frameWord s a n := by
  have m := inv.endpoint.refined.machine
  obtain ⟨ref,_,sid⟩ := m.user active
  have pid : s.external.task? pid1 = some ref.task := Option.get_mem ref.present
  obtain ⟨_,_,_,sp,_,vm,_⟩ := m.images.source
  have mapped : s.external.space? ref.task.space = some sp := by rw [sid]; exact vm
  let xs := (List.range 8).map (storedByte (BitVec.ofNat 64 n))
  have len : xs.length = 8 := by simp [xs]
  have folded : xs.foldr (fun b acc => acc*256+b.toNat) 0 = n := by
    let b := storedByte (BitVec.ofNat 64 n)
    change [b 0,b 1,b 2,b 3,b 4,b 5,b 6,b 7].foldr _ _ = n
    simp only [List.foldr_cons,List.foldr_nil,b,storedByte,BitVec.toNat_ofNat,Nat.mod_eq_of_lt small,
      Nat.shiftRight_eq_div_pow,UInt8.toNat_ofNat',Nat.reduceMul,Nat.reducePow]
    omega
  have fmt : littleBytes 8 n = octets xs := by
    simpa only [folded] using littleBytes_of_fold xs len
  have full : (sp.readPrefix s.external.backing .read a xs.length).bytes = xs := by
    apply (readPrefix_bytes xs a).mpr
    intro i
    have hi : i.val < 8 := by simpa only [len] using i.isLt
    have stored := seen i.val hi
    cases ok : AddressSpace.isUserAddress (a+i.val) with
    | false => simp [Control.gateByte,pid,mapped,ok] at stored
    | true =>
      refine ⟨rfl,?_⟩
      simpa [Control.gateByte,pid,mapped,ok,xs] using stored
  change bytesAt s a (littleBytes 8 n)
  rw [fmt]
  have sz : (octets xs).size = xs.length := by simp [octets,ByteArray.size]
  simp [bytesAt,memory,pid,mapped,sz,full,guard]

end ProvableZdr.Gate.Proof.CallSetup
