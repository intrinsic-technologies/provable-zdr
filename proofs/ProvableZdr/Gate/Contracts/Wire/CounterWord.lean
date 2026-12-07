import ProvableZdr.Gate.Contracts.Wire.ReplyCounterLoad
import ProvableZdr.Gate.Proof.Crypto.Word

namespace ProvableZdr.Gate.Proof.GateCase
open Prelude Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86Proofs X86.UserProcess

private theorem counter_encoding (v : BitVec 64) :
    littleBytes 8 v.toNat = octets ((List.range 8).map (storedByte v)) := by
  unfold littleBytes ByteArray.toList
  iterate 9 (rw [ByteArray.toList.loop]; simp only [be_size, Nat.reduceLT, Nat.reduceAdd,
    ite_true, ite_false, Nat.lt_irrefl])
  simp only [List.reverse_reverse, Standards.SECG.ECC.Encoding.natToOctets,
    ByteArray.get!, Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, Array.getElem?_map,
    Array.getElem?_range, ite_true, Option.map_some, Option.getD_some, Nat.reduceLT,
    Nat.reduceSub, Nat.reducePow, Nat.div_one]
  rw [show List.range 8 = [0,1,2,3,4,5,6,7] by decide]
  have reduce (k : Nat) : UInt8.ofNat (k % 256) = UInt8.ofNat k := by
    apply UInt8.toNat_inj.mp
    simp [UInt8.toNat_ofNat']
  simp [storedByte, Nat.shiftRight_eq_div_pow, octets, reduce]

/-- PID-1's eight observed little-endian bytes identify the architectural
load when PID 1 is selected. -/
theorem counter_word_of_bytes {h s w n} (inv : Invariant installed h s w)
    (active : gateUser s) (bounded : n < 2^64)
    (bytes : bytesAt s 0x5510d0 (littleBytes 8 n)) :
    memLoad s.external 0x5510d0 64 = BitVec.ofNat 64 n := by
  let v := BitVec.ofNat 64 n
  have enc : littleBytes 8 n = octets ((List.range 8).map (storedByte v)) := by
    simpa [v, Nat.mod_eq_of_lt bounded] using counter_encoding v
  let xs := (List.range 8).map (storedByte v)
  obtain ⟨_,_,_,sp,_,vm,_⟩ := inv.endpoint.refined.machine.images.source
  obtain ⟨task,_,sid⟩ := inv.endpoint.refined.machine.user active
  have pid : s.external.task? pid1 = some task.task := Option.get_mem task.present
  have selected : LinuxUserProofs.Memory.space s.external = sp := by
    simp [LinuxUserProofs.Memory.space, KernelData.currentSpace?, KernelData.currentTask?,
      active.1, pid, sid, vm]
  have full := bytes
  unfold bytesAt memory at full
  rw [Crypto.littleBytes_size,enc] at full
  simp only [pid,sid,vm,bind,Option.bind] at full
  let read := (sp.readPrefix s.external.backing .read 0x5510d0 8).bytes
  change (do guard (read.length == 8); pure (octets read)) = some (octets xs) at full
  have exactBytes : octets read = octets xs := by
    by_cases ok : read.length = 8
    · simpa [ok,guard] using full
    · simp [ok,guard,failure] at full
  have listEq : read = xs := by simpa [octets] using congrArg (fun b : ByteArray => b.data.toList) exactBytes
  have parsed : (sp.readPrefix s.external.backing .read 0x5510d0 xs.length).bytes = xs := by
    simpa [xs] using listEq
  apply memLoad_eq_of_memByte (by decide)
  intro i hi
  have small : i < 8 := hi
  obtain ⟨_,hit⟩ := (Crypto.readPrefix_bytes xs _).mp parsed ⟨i,by simpa [xs] using small⟩
  have address : ((0x5510d0 : BitVec 64) + BitVec.ofNat 64 i).toNat = 0x5510d0+i := by
    rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show i < 2^64 by omega)]
    exact Nat.mod_eq_of_lt (by change 0x5510d0+i < 2^64; omega)
  rw [memByte_kernel _ _ (by rw [address]; unfold LinuxUserProofs.Memory.userLimit; omega),selected,address]
  unfold AddressSpace.readByte? at hit
  unfold LinuxUserProofs.Memory.byte LinuxUserProofs.Memory.location
  cases loc : sp.resolve (0x5510d0+i) with
  | none => simp [loc] at hit
  | some loc' =>
    obtain ⟨m,page,off⟩ := loc'
    simp [loc,xs] at hit ⊢
    exact hit.2

/-- Before REP commits, the register load sees the old cursor counter.
Its architectural increment gives the counter named by the next ready phase. -/
theorem reply_word_of_send_record {h s w old k j} {f : Frame} (inv : Invariant installed h s w)
    (active : gateUser s) (kind : f.kind = 0x82)
    (record : SendRecord s (rxAt installed h) f (.ready k j) old) :
    memLoad s.external 0x5510d0 64 = BitVec.ofNat 64 old.next ∧
    memLoad s.external 0x5510d0 64 + 1 = BitVec.ofNat 64 j := by
  simp only [SendRecord, kind, ite_true] at record
  obtain ⟨⟨_,_,_,bytes,bound,_,_⟩,next⟩ := record
  have load := counter_word_of_bytes inv active bound bytes
  exact ⟨load,by rw [load,next]; exact BitVec.ofNat_add_ofNat _ _⟩

end ProvableZdr.Gate.Proof.GateCase
