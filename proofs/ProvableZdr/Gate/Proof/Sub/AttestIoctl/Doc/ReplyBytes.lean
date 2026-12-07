import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.DriverPacket
import ProvableZdr.Gate.Proof.Crypto.Word
import ProvableZdr.Gate.Contracts.Attempt.Wait
import ProvableZdr.Gate.Contracts.Launch.DeadlinesPrepSyscall

namespace ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls LinuxUserProofs Contracts.Wire

private theorem count_fold {n : Nat} (small : n ≤ 12288) :
    (littleEndianBytes n 8).foldr (fun b acc => acc*256 + b.toNat) 0 = n := by
  let digit := fun i => UInt8.ofNat (n / 2^(8*i))
  change [digit 0,digit 1,digit 2,digit 3,digit 4,digit 5,digit 6,digit 7].foldr _ _ = n
  simp only [digit,List.foldr_cons,List.foldr_nil,UInt8.toNat_ofNat',Nat.reduceMul,Nat.reducePow]
  omega

private theorem word_count {n : Nat} (small : n ≤ 12288) :
    littleBytes 8 n = octets (littleEndianBytes n 8) := by
  have enc := Crypto.littleBytes_of_fold (littleEndianBytes n 8) (by simp [littleEndianBytes])
  rwa [count_fold small] at enc

theorem replyHeader_count {response : List UInt8} (small : response.length ≤ 12288) :
    little ((octets (replyHeader response)).extract 24 32) = response.length := by
  have sub : (octets (replyHeader response)).extract 24 32 = octets (littleEndianBytes response.length 8) := by rfl
  rw [sub,little,Contracts.Attempt.toList_octets]
  simpa only [Nat.add_comm,Nat.mul_comm] using count_fold small

/-- A successful write can span several anonymous BSS pages. The layout separates every
backing cell and the original allocation cursor covers them all. -/
private theorem copiedByte {h s w} (inv : Invariant installed h s w) {sp : AddressSpace}
    (vm : s.external.space? ⟨0⟩ = some sp) {old new : BackingStore}
    (pages : old.nextPage = s.external.backing.nextPage) {a : Nat} {bytes : List UInt8}
    (lo : 0x408000 ≤ a) (hi : a + bytes.length ≤ 0x554728) (write : sp.writeBytes old a bytes = some new)
    (j : Nat) (inside : j < bytes.length) : sp.readByte? new .read (a+j) = some bytes[j] := by
  have m := inv.endpoint.refined.machine
  have data := Crypto.gateData_of_layout m.images m.privateWrites vm
  have cells (i : Nat) (lt : i < bytes.length) : ∃ mp p,
      sp.resolve (a+i) = some (mp,p,(a+i)%BackingStore.pageSize) ∧ mp.permissions.allows .read = true := by
    obtain ⟨mp,p,atMap,back,_,kind,perm⟩ := data (a+i) (by
      change 0x408000 ≤ _ ∧ _ < 0x408000+0x14c728; omega)
    simp only [AddressSpace.Mapping.pagePermissions,back,kind] at perm
    exact ⟨mp,p,by simp [AddressSpace.resolve,atMap,back],by rw [perm]; rfl⟩
  have byte := VM.byte_writeBytes_self write (fun i lt => by
    obtain ⟨mp,p,res,_⟩ := cells i lt
    have loc : LinuxUserProofs.Memory.location sp (a+i) = some (p,(a+i)%BackingStore.pageSize) := by simp [LinuxUserProofs.Memory.location,res]
    exact ⟨_,_,loc,pages ▸ (m.backingPages _ vm).allocated _ _ (VM.location_backing_page loc)⟩)
    (fun i _ k _ ne cell a1 a2 => ne (Nat.add_left_cancel (m.separateBacking _ vm _ _ cell a1 a2))) j inside
  obtain ⟨mp,p,res,perm⟩ := cells j inside
  simpa [AddressSpace.readByte?,LinuxUserProofs.Memory.byte,LinuxUserProofs.Memory.location,res,perm] using congrArg some byte

private theorem read_memory {s : KernelState} {sp : AddressSpace} {t : Task}
    (found : s.external.task? pid1 = some t) (mapped : s.external.space? t.space = some sp)
    {a : Nat} {bytes : List UInt8} (high : a + bytes.length ≤ 0x554728)
    (atByte : ∀ j, (lt : j < bytes.length) → sp.readByte? s.external.backing .read (a+j) = some bytes[j]) :
    memory s pid1 a bytes.length = some (octets bytes) := by
  have full := (Crypto.readPrefix_bytes bytes a).2 (fun j => ⟨by
    change decide (a+j.val < 2^47-4096) = true; apply decide_eq_true; omega,atByte j j.isLt⟩)
  simp [memory,found,mapped,full,guard]

/-- Read back the header, its length word, and the complete response from the same address space. -/
theorem replyBytes {h s w} (inv : Invariant installed h s w) {sp : AddressSpace}
    (vm : s.external.space? ⟨0⟩ = some sp) {u : KernelState} {t : Task}
    (found : u.external.task? pid1 = some t) (mapped : u.external.space? t.space = some sp)
    {response : List UInt8} (size : response.length ≤ 12288)
    (copied : ResponseCopies sp s.external.backing u.external.backing response) :
    memory u pid1 0x447a50 32 = some (octets (replyHeader response)) ∧
      wordAt u 0x447a68 (octets response).size ∧ bytesAt u 0x44e040 (octets response) := by
  obtain ⟨mid,body,header⟩ := copied
  have pages : mid.nextPage = s.external.backing.nextPage := by
    rcases body with ⟨_,rfl⟩ | write
    · rfl
    · exact VM.writeBytes_nextPage write
  have len := replyHeader_length response
  have hdr := copiedByte inv vm pages (by decide) (by rw [len]; decide) header
  have bodySize : (octets response).size = response.length := by simp [octets,ByteArray.size]
  refine ⟨len ▸ read_memory found mapped (by rw [len]; decide) hdr,?_,?_⟩
  · rw [bodySize]
    unfold wordAt bytesAt
    rw [Crypto.littleBytes_size,word_count size]
    have n : (littleEndianBytes response.length 8).length = 8 := by simp [littleEndianBytes]
    rw [← n]
    apply read_memory found mapped (by rw [n]; decide)
    intro j lt
    have hj : j < 8 := n ▸ lt
    have atOffset := hdr (24+j) (by omega)
    have offset : (0x447a50 : Nat) + (24+j) = 0x447a68+j := by omega
    rw [offset] at atOffset
    rw [atOffset]
    apply congrArg some
    unfold replyHeader
    rw [List.getElem_append_right (by change 24 ≤ 24+j; omega)]
    have prefixSize : (attestRawHeader.take (3*wordSize)).length = 24 := rfl
    simp only [prefixSize,Nat.add_sub_cancel_left]
    rfl
  · unfold bytesAt
    rw [bodySize]
    apply read_memory found mapped (by omega)
    intro j lt
    rcases body with ⟨rfl,_⟩ | write
    · cases lt
    · have kept := (privconst% ProvableZdr.Gate.Contracts.Launch.DeadlinesPrepSyscall ProvableZdr.Gate.Proof.Launch.writeBytes_readByte_away)
        (inv.endpoint.refined.machine.separateBacking _ vm) header (x := 0x44e040+j)
        (fun k hk => by rw [len] at hk; omega)
      rw [kept]
      exact copiedByte inv vm rfl (by decide) (by omega) write j lt

end ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc
