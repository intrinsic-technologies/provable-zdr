import ProvableZdr.Gate.Contracts.CallSetup.Arguments
import ProvableZdr.Gate.Proof.Crypto.Slices

namespace ProvableZdr.Gate.Proof.CallSetup
open Spec Spec.Gate Crypto LinuxUser Prelude X86

/-- A complete observation has a readable user byte at each offset. In
particular a descriptor length cannot alias another length modulo 2^64. -/
theorem observed_read {s a b} {t : Task} {space : AddressSpace}
    (pid : s.external.task? pid1 = some t) (vm : s.external.space? t.space = some space)
    (data : bytesAt s a b) (i : Fin b.size) :
    a+i.val < AddressSpace.userAddressLimit ∧
    space.readByte? s.external.backing .read (a+i.val) = some b[i.val] := by
  unfold bytesAt memory at data
  simp only [pid, vm, bind, Option.bind] at data
  let xs := (space.readPrefix s.external.backing .read a b.size).bytes
  have same : octets xs = b := by
    change (do guard (xs.length == b.size); pure (octets xs)) = some b at data
    by_cases len : xs.length = b.size
    · simpa [len,guard] using data
    · simp [len,guard,failure] at data
  have full : (space.readPrefix s.external.backing .read a b.data.toList.length).bytes = b.data.toList := by
    simpa [xs, octets] using congrArg (fun v : ByteArray => v.data.toList) same
  obtain ⟨user,byte⟩ := (readPrefix_bytes b.data.toList a).mp full ⟨i.val,by simpa using i.isLt⟩
  exact ⟨of_decide_eq_true user,by simpa [ByteArray.getElem_eq_getElem_data] using byte⟩

theorem observed_size {s a b r} (v : EntryView s r) (read : bytesAt s a b) : b.size < 2^64 := by
  by_cases empty : b.size = 0
  · omega
  · let last : Fin b.size := ⟨b.size-1,by omega⟩
    have user := (observed_read v.pid v.vm read last).1
    change a + (b.size-1) < AddressSpace.userAddressLimit at user
    have bound : AddressSpace.userAddressLimit < 2^64 := by decide
    omega

/-- A low process slice observed at entry can be used directly as the raw
HKDF input in the certificate's RAM, even when its length is zero. -/
theorem hkdf_input {s r im addr data} {v : EntryView s r} (foot : Footprint v im)
    (seen : bytesAt s addr data) (low : addr + data.size < 2^32) :
    Hkdf.Spec.Program.ValidInput r.external ⟨addr,data.size⟩ data := by
  refine ⟨low,hasBytes_of_bytesAt v.pid v.vm seen v.bytes ?_⟩
  intro i
  have l : addr+i.val < 2^32 := by have := i.isLt; omega
  have small : (BitVec.ofNat 64 (addr+i.val)).toNat = addr+i.val := Nat.mod_eq_of_lt (by omega)
  apply foot.low _ (by rw [small]; exact l)
  rw [small,(observed_read v.pid v.vm seen i).2]; rfl

/-- Compare a Rust slice descriptor with the same two words obtained from
the caller block. This uses both the pointer and the length from that row. -/
theorem hkdf_descriptor {s r} (v : EntryView s r) {b : ByteArray} {p q addr n : Nat}
    (ptr : wordAt s p addr) (len : wordAt s q n) (addrBound : addr < 2^64) (nBound : n < 2^64)
    (seen : ∃ x, x < 2^64 ∧ wordAt s p x ∧ wordAt s q b.size ∧ bytesAt s x b) :
    b.size = n ∧ bytesAt s addr b := by
  obtain ⟨x,small,ptr',len',data⟩ := seen
  obtain rfl := wordAt_unique small addrBound ptr' ptr
  exact ⟨wordAt_unique (observed_size v data) nBound len' len,data⟩

end ProvableZdr.Gate.Proof.CallSetup
