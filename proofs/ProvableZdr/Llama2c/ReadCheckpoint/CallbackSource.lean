import ProvableZdr.Llama2c.ReadCheckpoint.CallbackLayout
import ProvableZdr.Llama2c.ReadCheckpoint.RefillDestination
import ProvableZdr.Llama2c.ReadCheckpoint.HeaderSource
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointOffset
import ProvableZdr.Llama2c.ReadCheckpoint.FileOffset

namespace ProvableZdr.Llama2c.ReadCheckpoint
open X86 X86Proofs LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files LinuxUserProofs LinuxUserProofs.VM
open Musl.Stdio Img Mallocng ReadRequest ReadFileVector

/-- The two syscall variants use the same descriptor, backing-page table
and copy destinations, including a zero-length first iovec for a one-byte request. -/
def CallbackLayout.source {d buf sp pages bytes} {fd : BitVec 32} (l : CallbackLayout d buf)
    (f : File d d.mem) (number : f.file.descriptor=fd.toNat)
    (contents : FileImage d.mem f.file.file pages bytes)
    (sys : HeapSys d.mem) (inj : AllInjective d.mem) (cur : d.mem.currentSpace?=some sp)
    (single : OnlyCurrentSpace d.mem) (fresh : UnmappedFile sp f.file.file)
    (buffer : buf.toNat+1024≤AddressSpace.userAddressLimit)
    (dest : (word d.args 6).toNat+directLength d≤AddressSpace.userAddressLimit)
    (table : (vector d).toNat+32≤AddressSpace.userAddressLimit)
    (small : requested d≤maxRwCount) : ReadFile.Source d buf fd sp bytes.length pages := by
  have left := readDestination sys inj cur l.left
  have right := readDestination (n:=1024) sys inj cur l.right
  have range {p n : Nat} (h : p+n≤AddressSpace.userAddressLimit) : AddressSpace.isUserRange p n=true := by
    simp only [AddressSpace.isUserRange,Bool.and_eq_true,decide_eq_true_eq]; omega
  refine ⟨f,number,contents.contents,left,right,l.separate,?_,range buffer,fun _ => range dest,
    fun _ => table,small,fun r => fresh.vector r,fresh.scalar _,sys.ready.kvm⟩
  intro io member
  rcases List.mem_cons.mp member with rfl | member
  · exact single.codeApart cur left.writable
  · obtain rfl := List.mem_singleton.mp member
    exact single.codeApart cur right.writable

/-- Build the scalar and vector refill source for either regular descriptor
    using its original inode, backing pages and actual kernel offset. -/
theorem RegularFileRoom.callbackSource {c above kind d n v m sp initial inode pos bytes pages}
    (h : RegularFileRoom c above kind) (child : Fread.DataChild c n v m d)
    (view : Memory.space d.mem=Memory.space c.mem)
    (lt : n.toNat<(Fread.size c).toNat) (size : (Fread.size c).toNat≤28)
    (sys : HeapSys d.mem) (cur : d.mem.currentSpace?=some sp) (single : OnlyCurrentSpace d.mem)
    (fresh : UnmappedFile sp inode) (offset : FileOffset d.mem kind.fd inode pos)
    (fs : d.mem.fileSystem=initial.external.fileSystem) (file : Spec.Llama2c.FileIs initial inode bytes)
    (src : FileImage d.mem inode pages bytes) (cap : bytes.length+1051≤maxFileOffset)
    (position : pos≤bytes.length) (buffer : (Fread.fp c).toNat+1264≤AddressSpace.userAddressLimit)
    (dstLimit : (Fread.dst c).toNat+(Fread.size c).toNat≤AddressSpace.userAddressLimit)
    (stack : c.rsp.toNat+above≤AddressSpace.userAddressLimit) :
    ∃ s : ReadFile.Source d (regularBuf c) (BitVec.ofNat 32 kind.fd) sp bytes.length pages,
      s.file.file.file=inode ∧ s.file.file.openFile.offset=pos := by
  obtain ⟨dst,_,direct,_⟩ := callbackPositions child h.destWrite.1 lt
  have req : requested d≤1051 := by unfold requested; omega
  obtain ⟨f,fd,id,off⟩ := offset.file fs file (c:=d) (Nat.le_trans (Nat.add_le_add position req) cap)
  have layout := h.callbackLayout child view lt
  have bufNat : (regularBuf c).toNat=(Fread.fp c).toNat+240 := toNat_add_ofNat h.allocated.1 (by decide : 240<allocationBytes)
  have vectorNat : (vector d).toNat=c.rsp.toNat-136 := by
    unfold vector; rw [child.sp,BitVec.sub_sub]
    exact h.window.at_ (by decide : 136≤2208)
  have table : (vector d).toNat+32≤AddressSpace.userAddressLimit := by
    have := h.window.low; omega
  have num : f.file.descriptor=(BitVec.ofNat 32 kind.fd).toNat := by
    rw [fd]; rcases h.regular with rfl|rfl <;> rfl
  let found := layout.source (fd:=BitVec.ofNat 32 kind.fd) f num (id ▸ src) sys (h.window.injective.of_space view) cur single
    (id ▸ fresh) (by omega) (by omega) table (Nat.le_trans req (by decide))
  exact ⟨found,id,off⟩

/-- Choose the concrete checkpoint description and use its saved byte
position. Each of the five header items is at most 28 bytes. -/
theorem HeaderRoom.callbackSourceOfMetadata {c above d n v m sp inode pos body pages}
    (h : HeaderRoom c above) (child : Fread.DataChild c n v m d)
    (view : Memory.space d.mem=Memory.space c.mem)
    (lt : n.toNat<(Fread.size c).toNat) (header : (Fread.size c).toNat≤28)
    (sys : HeapSys d.mem) (cur : d.mem.currentSpace?=some sp) (single : OnlyCurrentSpace d.mem)
    (fresh : UnmappedFile sp inode) (offset : AtOffset d.mem inode pos)
    (file : RegularTmpfs d.mem.fileSystem inode)
    (src : FileImage d.mem inode pages (Spec.Llama2c.ckptBytes body))
    (length : body.length=Spec.Llama2c.bodyLen) (position : pos≤(Spec.Llama2c.ckptBytes body).length)
    (buffer : (Fread.fp c).toNat+1264≤AddressSpace.userAddressLimit)
    (stack : c.rsp.toNat+above≤AddressSpace.userAddressLimit) :
    ∃ s : ReadFile.Source d (checkpointBuf c) 3 sp (Spec.Llama2c.ckptBytes body).length pages,
      s.file.file.file=inode ∧ s.file.file.openFile.offset=pos := by
  obtain ⟨dst,_,direct,_⟩ := callbackPositions child h.destWrite.1 lt
  have req : requested d≤1051 := by unfold requested; omega
  have cap : (Spec.Llama2c.ckptBytes body).length+1051≤maxFileOffset := by
    simp only [Spec.Llama2c.ckptBytes,List.length_append,length]
    decide +kernel
  obtain ⟨f,fd,id,off⟩ := offset.fileOfMetadata file (c:=d) (Nat.le_trans (Nat.add_le_add position req) cap)
  have layout := h.callbackLayout child view lt
  have bufNat : (checkpointBuf c).toNat=(Fread.fp c).toNat+240 := toNat_add_ofNat h.allocated.1 (by decide : 240<allocationBytes)
  have vectorNat : (vector d).toNat=c.rsp.toNat-136 := by
    unfold vector; rw [child.sp,BitVec.sub_sub]
    exact h.window.at_ (by decide : 136≤2208)
  have table : (vector d).toNat+32≤AddressSpace.userAddressLimit := by
    have := h.window.low; omega
  have dlow := h.destHigh
  let found := layout.source (fd:=3) f fd (id ▸ src) sys (h.window.injective.of_space view) cur single
    (id ▸ fresh) (by omega) (by omega) table (Nat.le_trans req (by decide))
  exact ⟨found,id,off⟩

theorem HeaderRoom.callbackSource {c above d n v m sp initial inode pos body pages}
    (h : HeaderRoom c above) (child : Fread.DataChild c n v m d)
    (view : Memory.space d.mem=Memory.space c.mem)
    (lt : n.toNat<(Fread.size c).toNat) (header : (Fread.size c).toNat≤28)
    (sys : HeapSys d.mem) (cur : d.mem.currentSpace?=some sp) (single : OnlyCurrentSpace d.mem)
    (fresh : UnmappedFile sp inode) (offset : AtOffset d.mem inode pos)
    (fs : d.mem.fileSystem=initial.external.fileSystem)
    (file : Spec.Llama2c.FileIs initial inode (Spec.Llama2c.ckptBytes body))
    (src : FileImage d.mem inode pages (Spec.Llama2c.ckptBytes body))
    (length : body.length=Spec.Llama2c.bodyLen) (position : pos≤(Spec.Llama2c.ckptBytes body).length)
    (buffer : (Fread.fp c).toNat+1264≤AddressSpace.userAddressLimit)
    (stack : c.rsp.toNat+above≤AddressSpace.userAddressLimit) :
    ∃ s : ReadFile.Source d (checkpointBuf c) 3 sp (Spec.Llama2c.ckptBytes body).length pages,
      s.file.file.file=inode ∧ s.file.file.openFile.offset=pos :=
  by
    have cap : (Spec.Llama2c.ckptBytes body).length+1051≤maxFileOffset := by
      simp only [Spec.Llama2c.ckptBytes,List.length_append,length]
      decide +kernel
    exact h.regularRoom.callbackSource child view lt header sys cur single fresh offset fs file src cap position
      buffer (Nat.le_trans h.destHigh stack) stack

end ProvableZdr.Llama2c.ReadCheckpoint
