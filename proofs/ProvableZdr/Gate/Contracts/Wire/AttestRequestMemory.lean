import ProvableZdr.Gate.Contracts.Wire.AttestCopies
import ProvableZdr.Gate.Proof.SegmentLayout
import ProvableZdr.Gate.Proof.Invariant

namespace ProvableZdr.Gate.Contracts.Wire
open Spec Spec.Gate Proof LinuxUser LinuxUser.Syscalls LinuxUserProofs

def attestPrefix : List UInt8 :=
  [161,107,65,116,116,101,115,116,97,116,105,111,110,163,105,117,115,101,114,95,100,97,116,97,246,101,110,111,110,99,101,88,32]

def attestKeyHeader : List UInt8 := [106,112,117,98,108,105,99,95,107,101,121,88,65]

private theorem readByte_of_gateByte {s addr v t sp} (task : s.external.task? pid1 = some t)
    (vm : s.external.space? t.space = some sp) (read : Control.gateByte s addr = some v) :
    sp.readByte s.external.backing addr = v := by
  unfold Control.gateByte at read
  simp only [task,vm,bind,Option.bind] at read
  split at read <;> try contradiction
  unfold AddressSpace.readByte? at read
  cases loc : sp.resolve addr with
  | none => simp [loc] at read
  | some cell =>
    obtain ⟨m,p,o⟩ := cell
    simp [loc] at read
    exact (show sp.readByte s.external.backing addr = _ by simp [AddressSpace.readByte,loc]).trans read.2

private theorem extract_region {xs ys : List UInt8} {atByte : Nat}
    (fits : atByte + ys.length ≤ xs.length)
    (value : ∀ i : Fin ys.length, xs[atByte+i.val]'(by have := i.isLt; omega) = ys[i.val]) :
    (xs.drop atByte).take ys.length = ys := by
  apply List.ext_getElem
  · simp; omega
  · intro i hi hj
    simpa only [List.getElem_take,List.getElem_drop'] using value ⟨i,hj⟩

private theorem measured_slices (s : KernelState) (request : List UInt8) (nonce key : ByteArray)
    (nsize : nonce.size = 32) (ksize : key.size = 65)
    (header : ∀ j : Fin attestPrefix.length, Control.gateByte s (0x447bb0+j.val) = some attestPrefix[j.val])
    (nonceBytes : ∀ j : Fin nonce.size, Control.gateByte s (0x447bd1+j.val) = some nonce[j.val])
    (keyHeader : ∀ j : Fin attestKeyHeader.length, Control.gateByte s (0x447bf1+j.val) = some attestKeyHeader[j.val])
    (keyBytes : ∀ j : Fin key.size, Control.gateByte s (0x447bfe+j.val) = some key[j.val])
    (len : request.length = 143)
    (obs : ∀ (i : Nat) (hi : i < 143) {v}, Control.gateByte s (0x447bb0+i) = some v →
      request[i]'(by omega) = v) :
    request.take 33 = attestPrefix ∧ (request.drop 33).take 32 = nonce.data.toList ∧
    (request.drop 65).take 13 = attestKeyHeader ∧ request.drop 78 = key.data.toList := by
  refine ⟨?_,?_,?_,?_⟩
  · exact extract_region (xs := request) (atByte := 0) (ys := attestPrefix) (by rw [len]; decide)
      (fun j => by simpa only [Nat.zero_add] using obs j.val (by have := j.isLt; change _ < 33 at this; omega) (header j))
  · have size : nonce.data.toList.length = 32 := by simpa using nsize
    rw [← size]
    apply extract_region (by omega)
    intro j
    apply obs _ (by have := j.isLt; omega)
    simpa only [← Nat.add_assoc,ByteArray.getElem_eq_getElem_data,Array.getElem_toList]
      using nonceBytes ⟨j,by simp⟩
  · apply extract_region (ys := attestKeyHeader) (by rw [len]; decide)
    intro j
    apply obs _ (by have := j.isLt; change _ < 13 at this; omega)
    simpa only [← Nat.add_assoc] using keyHeader j
  · have size : key.data.toList.length = 65 := by simpa using ksize
    have all : (request.drop 78).take key.data.toList.length = request.drop 78 := by
      apply List.take_of_length_le; simp [len,size]
    rw [← all]
    apply extract_region (by omega)
    intro j
    apply obs _ (by have := j.isLt; omega)
    simpa only [← Nat.add_assoc,ByteArray.getElem_eq_getElem_data,Array.getElem_toList]
      using keyBytes ⟨j,by simp⟩

private theorem page_full {sp : AddressSpace} {back : BackingStore} {a n : Nat}
    {m : AddressSpace.Mapping} (mapped : sp.mappingAt? a = some m)
    (access : m.kernelAllows .read = true) (allocated : m.backing.any back.allocated = true)
    (pos : n ≠ 0) (pages : BackingStore.pagesSpanned a n = 1)
    (fits : a+n ≤ (a/BackingStore.pageSize+1)*BackingStore.pageSize) :
    sp.accessiblePrefix back .read a n = n := by
  change sp.mapping? (a/BackingStore.pageSize) = some m at mapped
  simp [AddressSpace.accessiblePrefix,pos,pages,AddressSpace.accessiblePrefix.go,mapped,access,allocated,
    Nat.min_eq_left fits]

theorem bss_read_page {h s addr} (layout : Control.ImageLayout h s)
    (lo : 0x408000 ≤ addr) (hi : addr-0x408000 < 0x14c728) :
    ∃ sp m, s.external.space? ⟨0⟩ = some sp ∧ sp.mappingAt? addr = some m ∧
      m.kernelAllows .read = true ∧ m.backing.any s.external.backing.allocated = true := by
  let bss : Loader.LoadSegment := ⟨6,0,0x408000,0,0x14c728,4096⟩
  have member : bss ∈ Qemu.image.loads := List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
  obtain ⟨sp,m,page,base,mapped,back,perms,alloc,_⟩ := layout.segment member (off := addr-0x408000) hi
  rw [show bss.vaddr + (addr-0x408000) = addr from Nat.add_sub_of_le lo] at mapped
  refine ⟨sp,m,base,mapped,?_,?_⟩
  · simp [AddressSpace.Mapping.kernelAllows,AddressSpace.Mapping.present,back,perms,bss,
      Loader.LoadSegment.permissions,AddressSpace.Permissions.allows,Loader.PF_R,Loader.PF_W,Loader.PF_X]
  · simpa [back,BackingStore.allocated] using alloc

/-- An allocated, readable BSS buffer contained in a single page. -/
theorem bss_scalar_page {h s a n} (layout : Control.ImageLayout h s)
    (lo : 0x408000 ≤ a) (hi : a-0x408000 < 0x14c728) (pos : n ≠ 0)
    (pages : BackingStore.pagesSpanned a n = 1)
    (fits : a+n ≤ (a/BackingStore.pageSize+1)*BackingStore.pageSize) :
    ∃ sp, s.external.space? ⟨0⟩ = some sp ∧ sp.accessiblePrefix s.external.backing .read a n = n := by
  obtain ⟨sp,m,vm,mapped,access,allocated⟩ := bss_read_page layout lo hi
  exact ⟨sp,vm,page_full mapped access allocated pos pages fits⟩

private theorem request_page {h s w} (inv : Invariant installed h s w)
    (selected : s.external.current = some pid1) :
    ∃ t sp, s.external.task? pid1 = some t ∧ s.external.space? t.space = some sp ∧
      s.external.currentSpace? = some sp ∧ sp.accessiblePrefix s.external.backing .read 0x447bb0 143 = 143 := by
  have layout := inv.endpoint.refined.machine.images
  obtain ⟨t,task,_⟩ := inv.endpoint.pid1Process.task
  obtain ⟨sp,m,base,mapped,allow,backed⟩ := bss_read_page (addr := 0x447bb0) layout (by decide) (by decide)
  have vm : s.external.space? t.space = some sp := by rw [layout.taskSpace t task]; exact base
  have current : s.external.currentSpace? = some sp := by
    simp [KernelData.currentSpace?,KernelData.currentTask?,selected,task,vm]
  have full := page_full (n := 143) mapped allow backed (by decide) (by decide) (by decide)
  exact ⟨t,sp,task,vm,current,full⟩

private theorem gathered {s : KernelState} {t : Task} {sp : AddressSpace}
    (task : s.external.task? pid1 = some t) (vm : s.external.space? t.space = some sp)
    (a n : Nat) (full : sp.accessiblePrefix s.external.backing .read a n = n) :
    ∃ xs : List UInt8, sp.readBytes s.external.backing a n = some xs ∧ xs.length = n ∧
      ∀ (i : Nat) (hi : i < xs.length) {v}, Control.gateByte s (a+i) = some v → xs[i] = v := by
  let xs := (List.range n).map (fun i => sp.readByte s.external.backing (a+i))
  refine ⟨xs,by simp [AddressSpace.readBytes,full,guard,bind,Option.bind,pure,xs],by simp [xs],?_⟩
  intro i hi v vread
  simpa [xs] using readByte_of_gateByte task vm vread

set_option maxRecDepth 65536 in
/-- At the ioctl, the input copy traverses the single backed BSS page holding
the encoder buffer. The nonce and key are read from offsets 33 and 78 of that
buffer. Each of the four list equations follows from its memory bytes. -/
theorem attestation_request_from_memory {h s w} (inv : Invariant installed h s w)
    (selected : s.external.current = some pid1) (nonce key : ByteArray)
    (nsize : nonce.size = 32) (ksize : key.size = 65)
    (header : ∀ j : Fin attestPrefix.length, Control.gateByte s (0x447bb0+j.val) = some attestPrefix[j.val])
    (nonceBytes : ∀ j : Fin nonce.size, Control.gateByte s (0x447bd1+j.val) = some nonce[j.val])
    (keyHeader : ∀ j : Fin attestKeyHeader.length, Control.gateByte s (0x447bf1+j.val) = some attestKeyHeader[j.val])
    (keyBytes : ∀ j : Fin key.size, Control.gateByte s (0x447bfe+j.val) = some key[j.val])
    (rest : List Answer) (growths : Option (List (AddressSpaceId × Nat))) (cpu : CpuInfo) :
    ∃ request : List UInt8,
      (readUserBytes 0x447bb0 143).run ⟨s.external,.ok :: rest,[],growths,cpu⟩ =
        .ok (some request,⟨s.external,rest,[],growths,cpu⟩) ∧
      request.take 33 = attestPrefix ∧ (request.drop 33).take 32 = nonce.data.toList ∧
      (request.drop 65).take 13 = attestKeyHeader ∧ request.drop 78 = key.data.toList := by
  obtain ⟨t,sp,task,vm,current,full⟩ := request_page inv selected
  obtain ⟨request,read,len,values⟩ := gathered task vm _ _ full
  have obs (i : Nat) (hi : i < 143) {v : UInt8} (read : Control.gateByte s (0x447bb0+i) = some v) :
      request[i]'(by omega) = v := values i (by omega) read
  exact ⟨request,ioctl_copy_input current (by decide) (by decide) full read,
    measured_slices s request nonce key nsize ksize header nonceBytes keyHeader keyBytes len obs⟩

/-- Four native words at RSP+0x80 in block 90. Their locations refer to the
dispatcher stack before the wrapper pushes its return word. -/
def attestRawHeader : List UInt8 :=
  [0xb0,0x7b,0x44,0,0,0,0,0, 143,0,0,0,0,0,0,0,
   0x40,0xe0,0x44,0,0,0,0,0, 0,0x30,0,0,0,0,0,0]

theorem ioctl_raw_header_read {h s w} (inv : Invariant installed h s w)
    (selected : s.external.current = some pid1)
    (stored : ∀ j : Fin 32, Control.gateByte s (0x447a50+j.val) = some attestRawHeader[j.val]!)
    (rest : List Answer) (cpu : CpuInfo) :
    (readUserBytes 0x447a50 Nsm.rawSize).run ⟨s.external,.ok :: rest,[],some [],cpu⟩ =
      .ok (some attestRawHeader,⟨s.external,rest,[],some [],cpu⟩) := by
  have layout := inv.endpoint.refined.machine.images
  obtain ⟨t,task,_⟩ := inv.endpoint.pid1Process.task
  obtain ⟨sp,m,base,mapped,allow,backed⟩ := bss_read_page (addr := 0x447a50) layout (by decide) (by decide)
  have vm : s.external.space? t.space = some sp := by rw [layout.taskSpace t task]; exact base
  have current : s.external.currentSpace? = some sp := by
    simp [KernelData.currentSpace?,KernelData.currentTask?,selected,task,vm]
  have full := page_full (n := 32) mapped allow backed (by decide) (by decide) (by decide)
  obtain ⟨raw,read,len,byte⟩ := gathered task vm _ _ full
  have eq : raw = attestRawHeader := by
    apply List.ext_getElem len
    intro i hi hj
    simpa only [getElem!_pos attestRawHeader i hj] using byte i hi (stored ⟨i,len ▸ hi⟩)
  exact eq ▸ ioctl_copy_input current (by decide) (by decide) full read

end ProvableZdr.Gate.Contracts.Wire
