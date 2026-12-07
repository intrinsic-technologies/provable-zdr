import ProvableZdr.Gate.Contracts.Launch.Inputs
import ProvableZdr.Gate.Proof.Crypto.Operation
import ProvableZdr.Gate.Proof.Crypto.Word

namespace ProvableZdr.Gate.Proof.CallSetup
open Spec Spec.Gate LinuxUser LinuxUserProofs Crypto

/-- Read the actual payload at a fixed-size caller buffer, including the empty case. -/
theorem observed_bytes {s : KernelState} {task space} (pid : s.external.task? pid1 = some task)
    (vm : s.external.space? task.space = some space) (a n : Nat)
    (user : a + n ≤ AddressSpace.userAddressLimit)
    (mapped : ∀ i : Fin n, (space.readByte? s.external.backing .read (a + i.val)).isSome) :
    ∃ b : ByteArray, b.size = n ∧ bytesAt s a b := by
  let data := Array.ofFn fun i : Fin n =>
    (space.readByte? s.external.backing .read (a+i.val)).get (mapped i)
  let b : ByteArray := ⟨data⟩
  have size : b.size = n := Array.size_ofFn
  have len : data.toList.length = n := by simp [data]
  have full := (readPrefix_bytes (space := space) (backing := s.external.backing) data.toList a).2
    (fun i => by
      refine ⟨decide_eq_true (show a + i.val < AddressSpace.userAddressLimit by have := i.isLt; omega), ?_⟩
      let j : Fin n := ⟨i.val, by have := i.isLt; omega⟩
      simp [data])
  rw [len] at full
  refine ⟨b, size, ?_⟩
  simp [bytesAt, memory, pid, vm, size, full, len, octets, b, guard]

theorem bytesAt_unique {s : KernelState} {a : Nat} {x y : ByteArray} (same : x.size = y.size)
    (left : bytesAt s a x) (right : bytesAt s a y) : x = y := by
  unfold bytesAt at left right
  rw [same] at left
  exact Option.some.inj (left.symm.trans right)

theorem wordAt_unique {s a p q} (lp : p < 2^64) (lq : q < 2^64)
    (wp : wordAt s a p) (wq : wordAt s a q) : p = q := by
  have bytes := bytesAt_unique ((littleBytes_size p).trans (littleBytes_size q).symm) wp wq
  have rev := congrArg (fun b : ByteArray => b.data.toList.reverse.toArray) bytes
  have eq : Hpke.be 8 p = Hpke.be 8 q := by
    apply ByteArray.ext
    simpa [littleBytes, octets, packed_list] using rev
  exact (u64_roundtrip _ lp).symm.trans ((congrArg Hpke.fromBE eq).trans (u64_roundtrip _ lq))

end ProvableZdr.Gate.Proof.CallSetup
