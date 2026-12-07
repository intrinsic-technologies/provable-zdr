import ProvableZdr.Gate.Contracts.Receive.ReadFrameMonitor
import ProvableZdr.Gate.Contracts.Receive.WeightsHelpers
import ProvableZdr.Gate.Contracts.Wire.ReadResumeDispatch
import ProvableZdr.Gate.Contracts.Wire.AttestPublicBytes

/-! # `ModelFileReady` and BSS-safe copies for `readFrame`

Provides `ModelFileReady` and BSS-safe copy lemmas for `readFrame`, excluding the reply and resume
frames of PID 1's `SYS_read` (`read_reply_bss_rel`, `read_resume_bss_rel`).

Exports:
* `ModelFileReady s off`: bundles the 7 file-7 conjuncts of `WeightsEntry` (using `bytesAt` at
  `0x5510dc` so it remains valid even when PID 1 is blocked or parked).
* `ModelFileReady.of_ext`, `ModelFileReady.of_applyByteStores`, `ModelFileReady.of_solo_nonrun`,
  `ModelFileReady.of_pending_nonreply`, `blocked_nonresume_solo`: preservation across non-read
  steps.
* `ReadBssRel`, `BssSpaceReady`, `bss_copyToUser_rel`: preservation of `Control.gateByte` outside
  `[buf, buf + count)` and of `ModelFileReady` across a copy into PID 1's BSS. -/

namespace ProvableZdr.Gate.Proof.Receive
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.Bridge
open LinuxUserProofs.EngineProjection LinuxUser.Syscalls LinuxUser.Syscalls.Socket
open LinuxUser.Syscalls.Socket.Message LinuxUser.Syscalls.Files
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift CallSetup CryptoBridge
open Contracts.Wire

/-! ### 1. `ModelFileReady` and byte/word helpers -/

/-- Data witness for all file-7 invariants required at `WeightsEntry` (`0x400da8`), stored with
`bytesAt` at `0x5510dc` so it is independent of whether PID 1 is currently selected. -/
structure ModelFileReadyData (s : KernelState) (off : Nat) where
  fd : Nat
  opened : OpenFile
  md : FileMetadata
  sz : Nat
  ps : VM.FilePageMap
  fdSmall : fd ≤ 0x7fffffff
  fdBytes : bytesAt s 0x5510dc (littleBytes 4 fd)
  lookup : descriptorFile? s pid1 fd = some opened
  target : opened.target = .file 7
  writable : opened.Writable
  offset : opened.offset = off
  meta7 : s.external.fileSystem.metadata.get? 7 = some md
  vm : VM.FileWriteInvariant s.external 7 sz ps
  storage : Files.WeightsStorage 222 s.external

/-- Prop-valued file-7 invariant required at `WeightsEntry` (`0x400da8`). -/
def ModelFileReady (s : KernelState) (off : Nat) : Prop :=
  Nonempty (ModelFileReadyData s off)

private theorem readPrefix_bytes_eq {sp1 sp2 : AddressSpace} {b1 b2 : BackingStore} (addr len : Nat)
    (eq : ∀ j < len, AddressSpace.isUserAddress (addr + j) = true →
      sp1.readByte? b1 .read (addr + j) = sp2.readByte? b2 .read (addr + j)) :
    (sp1.readPrefix b1 .read addr len).bytes = (sp2.readPrefix b2 .read addr len).bytes := by
  induction len generalizing addr with
  | zero => rfl
  | succ n ih =>
    cases huser : AddressSpace.isUserAddress addr
    · simp [AddressSpace.readPrefix, huser]
    have head := eq 0 (Nat.succ_pos _) (by simpa using huser)
    simp only [Nat.add_zero] at head
    have tail := ih (addr + 1) (fun j hj hu => by
      simpa only [Nat.add_assoc, Nat.add_comm 1 j] using
        eq (j + 1) (by omega) (by simpa only [Nat.add_assoc, Nat.add_comm 1 j] using hu))
    cases hbyte : sp2.readByte? b2 .read addr <;> simp [AddressSpace.readPrefix, huser, head, hbyte, tail]

theorem bytesAt_of_gateByte_eq {s u : KernelState} {addr : Nat} {bs : ByteArray}
    (old : bytesAt s addr bs) (hNonEmpty : 0 < bs.size)
    (eq : ∀ i < bs.size, Control.gateByte u (addr + i) = Control.gateByte s (addr + i)) :
    bytesAt u addr bs := by
  have hgb0 : Control.gateByte s (addr + 0) = some bs[0] :=
    Contracts.Wire.gateByte_of_bytesAt old ⟨0, hNonEmpty⟩
  have hgbU0 : Control.gateByte u (addr + 0) = some bs[0] := (eq 0 hNonEmpty).trans hgb0
  unfold bytesAt memory at old ⊢
  cases hts : s.external.task? pid1 with
  | none => simp [hts] at old
  | some tS =>
    cases hspS : s.external.space? tS.space with
    | none => simp [hts, hspS] at old
    | some spS =>
      simp only [hts, hspS, bind, Option.bind] at old
      cases htu : u.external.task? pid1 with
      | none => simp [Control.gateByte, htu] at hgbU0
      | some tU =>
        cases hspU : u.external.space? tU.space with
        | none => simp [Control.gateByte, htu, hspU] at hgbU0
        | some spU =>
          simp only [hspU, bind, Option.bind]
          have hpref := readPrefix_bytes_eq (sp1 := spU) (sp2 := spS)
            (b1 := u.external.backing) (b2 := s.external.backing) addr bs.size (fun j hj huser => by
              simpa [Control.gateByte, htu, hspU, hts, hspS, huser] using eq j hj)
          rw [hpref]; exact old

theorem littleBytes4_eq (n : Nat) :
    littleBytes 4 n = ⟨#[UInt8.ofNat (n % 256), UInt8.ofNat (n / 256 % 256),
      UInt8.ofNat (n / 65536 % 256), UInt8.ofNat (n / 16777216 % 256)]⟩ := by
  unfold littleBytes octets Hpke.be Standards.SECG.ECC.Encoding.natToOctets
  have hr : Array.range 4 = #[0, 1, 2, 3] := by decide
  rw [hr]
  simp [ByteArray.toList, ByteArray.toList.loop, Array.map, ByteArray.size, ByteArray.get!]

theorem littleBytes4_size (n : Nat) : (littleBytes 4 n).size = 4 := by
  rw [littleBytes4_eq]; rfl

theorem memLoad32_of_bytesAt_littleBytes4 {h : List Edge} {s : KernelState} {addr : BitVec 64} {v : Nat}
    (m : Control.MachineControl h s) (active : Control.selected s)
    (lo : 0x408000 ≤ addr.toNat) (hi : addr.toNat + 4 ≤ 0x554728)
    (hSmall : v < 2^32) (hBytes : bytesAt s addr.toNat (littleBytes 4 v)) :
    memLoad s.external addr 32 = BitVec.ofNat 32 v := by
  have hsz : (littleBytes 4 v).size = 4 := littleBytes4_size v
  apply memLoad_eq_of_memByte (n := 32) (by decide)
  intro i hi'
  have hi4 : i < 4 := hi'
  have hw := weights_bss_word_byte m active addr (memLoad s.external addr 32) rfl i hi4
    (by omega) (by omega)
  have hg := Contracts.Wire.gateByte_of_bytesAt hBytes ⟨i, by rw [hsz]; exact hi4⟩
  have hbe : (littleBytes 4 v)[i]'(by rw [hsz]; exact hi4) = UInt8.ofNat (v / 2 ^ (8 * i)) := by
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl
    · simp only [littleBytes4_eq, ByteArray.getElem_eq_getElem_data]
      apply UInt8.toNat_inj.mp; simp [UInt8.toNat_ofNat']
    · simp only [littleBytes4_eq, ByteArray.getElem_eq_getElem_data]
      apply UInt8.toNat_inj.mp; simp [UInt8.toNat_ofNat']
    · simp only [littleBytes4_eq, ByteArray.getElem_eq_getElem_data]
      apply UInt8.toNat_inj.mp; simp [UInt8.toNat_ofNat']
    · simp only [littleBytes4_eq, ByteArray.getElem_eq_getElem_data]
      apply UInt8.toNat_inj.mp; simp [UInt8.toNat_ofNat']
  have hEq : storedByte (memLoad s.external addr 32) i = UInt8.ofNat (v / 2 ^ (8 * i)) := by
    have := Option.some.inj (hw.symm.trans hg)
    exact this.trans hbe
  rw [← storedByte_memLoad (n := 32) s.external addr i hi4, hEq]
  apply UInt8.toNat_inj.mp
  simp [storedByte, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hSmall, Nat.shiftRight_eq_div_pow,
    UInt8.toNat_ofNat']

theorem ModelFileReadyData.fdMem {h : List Edge} {s : KernelState} {off} (r : ModelFileReadyData s off)
    (m : Control.MachineControl h s) (active : Control.selected s) :
    memLoad s.external 0x5510dc 32 = BitVec.ofNat 32 r.fd :=
  memLoad32_of_bytesAt_littleBytes4 m active (by decide) (by decide)
    (by have := r.fdSmall; omega) r.fdBytes

theorem ModelFileReady.of_ext {s u : KernelState} {off : Nat}
    (ext : u.external = s.external) (hr : ModelFileReady s off) : ModelFileReady u off := by
  obtain ⟨r⟩ := hr
  exact ⟨⟨r.fd, r.opened, r.md, r.sz, r.ps, r.fdSmall, by simpa [bytesAt, memory, ext] using r.fdBytes,
    by simpa [descriptorFile?, ext] using r.lookup, r.target, r.writable, r.offset,
    by rw [ext]; exact r.meta7, by rw [ext]; exact r.vm, by rw [ext]; exact r.storage⟩⟩

theorem ModelFileReady.of_applyByteStores {h : List Edge} {s u : KernelState} {off : Nat} {xs : List (Nat × UInt8)}
    (m : Control.MachineControl h s) (active : Control.selected s)
    (ext : u.external = {s.external with
      backing := Cleanup.applyByteStores (LinuxUserProofs.Memory.space s.external) s.external.backing xs})
    (away : ∀ x ∈ xs, ∀ j < 4, x.1 ≠ 0x5510dc + j)
    (hr : ModelFileReady s off) : ModelFileReady u off := by
  obtain ⟨r⟩ := hr
  obtain ⟨vm', stor'⟩ := fileWriteInv_of_applyByteStores ext r.vm r.storage
  have hBytes : bytesAt u 0x5510dc (littleBytes 4 r.fd) := by
    apply bytesAt_of_gateByte_eq r.fdBytes (by rw [littleBytes4_size]; decide)
    intro i hi
    rw [littleBytes4_size] at hi
    exact gateByte_applyByteStores_outside m active ext (fun x hx => away x hx i hi)
  have hLook : descriptorFile? u pid1 r.fd = some r.opened := by
    simpa [descriptorFile?, KernelData.task?, KernelData.fileTable?, ext] using r.lookup
  exact ⟨⟨r.fd, r.opened, r.md, r.sz, r.ps, r.fdSmall, hBytes, hLook, r.target, r.writable, r.offset,
    by rw [ext]; exact r.meta7, vm', stor'⟩⟩

/-! ### 2. Non-resume steps while PID 1 is `.blocked`, and non-run steps while `.parked` (solo) -/

/-! ### 3. `ReadBssRel`: BSS-safe `copyToUser`, `scatter`, `Vsock.receive`, `.reply`, and `.resume` -/

/-- Memory/table relation across PID 1's `SYS_read` (`copyToUser`, `Vsock.receive`, `.reply`,
`.resume`) targeting `[buf, buf + count)` inside PID 1's BSS (`[0x408000, 0x554728)`). -/
structure ReadBssRel (buf count : Nat) (k u : KernelData) : Prop where
  pid1Meta : ∀ t, k.task? pid1 = some t → ∃ t', u.task? pid1 = some t' ∧
    t'.space = t.space ∧ t'.fileTable = t.fileTable
  processes : u.processes = k.processes
  fileTables : u.fileTables = k.fileTables
  openFiles : u.openFiles = k.openFiles
  fileSystem : u.fileSystem = k.fileSystem
  nsmRequests : u.drivers.nsmRequests = k.drivers.nsmRequests
  spaces : u.spaces = k.spaces
  kvm : u.drivers.kvm = k.drivers.kvm
  nextPage : u.backing.nextPage = k.backing.nextPage
  bssOutside : ∀ a, Pid1BssAddress a → (∀ i < count, a ≠ buf + i) →
    gateByteData u a = gateByteData k a
  unmappedPage : ∀ p, (∀ sp, k.space? ⟨0⟩ = some sp → ∀ a, VM.backingPage sp a ≠ some p) →
    ∀ off < BackingStore.pageSize, u.backing.read p off = k.backing.read p off

theorem ReadBssRel.refl (buf count : Nat) (k : KernelData) : ReadBssRel buf count k k :=
  ⟨fun t h => ⟨t, h, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩

theorem ReadBssRel.trans {buf count : Nat} {k v u : KernelData}
    (a : ReadBssRel buf count k v) (b : ReadBssRel buf count v u) :
    ReadBssRel buf count k u :=
  ⟨fun t ht => by
     obtain ⟨t1, ht1, hs1, hf1⟩ := a.pid1Meta t ht
     obtain ⟨t2, ht2, hs2, hf2⟩ := b.pid1Meta t1 ht1
     exact ⟨t2, ht2, hs2.trans hs1, hf2.trans hf1⟩,
   b.processes.trans a.processes,
   b.fileTables.trans a.fileTables, b.openFiles.trans a.openFiles,
   b.fileSystem.trans a.fileSystem, b.nsmRequests.trans a.nsmRequests,
   b.spaces.trans a.spaces, b.kvm.trans a.kvm, b.nextPage.trans a.nextPage,
   fun addr r aw => (b.bssOutside addr r aw).trans (a.bssOutside addr r aw),
   fun p hunm off ho => (b.unmappedPage p (fun sp hsp =>
     hunm sp (by simpa only [KernelData.space?, a.spaces] using hsp)) off ho).trans (a.unmappedPage p hunm off ho)⟩

theorem ReadBssRel.of_queuedState (buf count : Nat) (k : KernelData) (id peer q rest) :
    ReadBssRel buf count k (queuedState k id peer q rest) :=
  ⟨fun t h => ⟨t, h, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩

theorem ReadBssRel.of_setTask_pid1 (buf count : Nat) (k : KernelData) (t t' : Task)
    (hFind : k.task? pid1 = some t) (hSp : t'.space = t.space) (hFt : t'.fileTable = t.fileTable) :
    ReadBssRel buf count k (k.setTask pid1 t') := by
  refine ⟨fun t0 ht0 => ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun a _ _ => ?_, fun _ _ _ _ => rfl⟩
  · obtain rfl := Option.some.inj (hFind.symm.trans ht0)
    exact ⟨t', by simp [task?_setTask], hSp, hFt⟩
  · unfold gateByteData
    rw [task?_setTask]
    simp only [ite_true, KernelData.space?, KernelData.setTask, hFind, bind, Option.bind, hSp]

/-- `ReadBssRel` preserves `ModelFileReady` whenever `[buf, buf + count)` avoids `[0x5510dc, 0x5510e0)`. -/
theorem ReadBssRel.modelFileReady {s u : KernelState} {buf count off : Nat}
    (rel : ReadBssRel buf count s.external u.external)
    (disj : ∀ i < count, ∀ j < 4, buf + i ≠ 0x5510dc + j)
    (hr : ModelFileReady s off) : ModelFileReady u off := by
  obtain ⟨r⟩ := hr
  have hBytes : bytesAt u 0x5510dc (littleBytes 4 r.fd) := by
    apply bytesAt_of_gateByte_eq r.fdBytes (by rw [littleBytes4_size]; decide)
    intro j hj
    rw [littleBytes4_size] at hj
    exact rel.bssOutside (0x5510dc + j) (by unfold Pid1BssAddress; omega) (fun i hi hEq => disj i hi j hj hEq.symm)
  have hLook : descriptorFile? u pid1 r.fd = some r.opened := by
    have hlook := r.lookup
    unfold descriptorFile? at hlook ⊢
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hlook ⊢
    obtain ⟨tk, htk, tab, htab, ent, hent, hofd⟩ := hlook
    obtain ⟨tk', htk', _, hft'⟩ := rel.pid1Meta tk htk
    refine ⟨tk', htk', tab, ?_, ent, hent, ?_⟩
    · simpa only [KernelData.fileTable?, rel.fileTables, hft'] using htab
    · simpa only [rel.openFiles] using hofd
  have hFileByte : ∀ q, FileContents.byte r.ps u.external.backing q = FileContents.byte r.ps s.external.backing q := by
    intro q
    unfold FileContents.byte
    cases hq : r.ps.get? (q / BackingStore.pageSize) with
    | none => rfl
    | some p =>
      rw [Std.TreeMap.get?_eq_getElem?] at hq
      exact rel.unmappedPage p (fun sp hsp a hbp => (r.vm.mapped ⟨0⟩ sp hsp a p hbp).2 _ hq)
        (q % BackingStore.pageSize) (Nat.mod_lt _ (by decide))
  have hVm : VM.FileWriteInvariant u.external 7 r.sz r.ps := by
    refine ⟨rel.fileSystem ▸ r.vm.contents, {r.vm.layout with allocated := fun h => rel.nextPage ▸ r.vm.layout.allocated h},
      fun q hq => (hFileByte q).trans (r.vm.canonical q hq), ?_, ?_, by simpa [VM.NoFileMappings, rel.spaces] using r.vm.unmapped⟩
    · intro f hne n ps' hget i p hpi
      have h0 := r.vm.other f hne n ps' (rel.fileSystem ▸ hget) hpi
      exact ⟨rel.nextPage ▸ h0.1, h0.2⟩
    · intro sid sp hsp a p hbp
      have h0 := r.vm.mapped sid sp (by simpa [KernelData.space?, rel.spaces] using hsp) a p hbp
      exact ⟨rel.nextPage ▸ h0.1, h0.2⟩
  have hStor : Files.WeightsStorage 222 u.external :=
    ⟨rel.nextPage ▸ r.storage.cursor, fun sz' ps' hc => r.storage.contents sz' ps' (rel.fileSystem ▸ hc)⟩
  exact ⟨⟨r.fd, r.opened, r.md, r.sz, r.ps, r.fdSmall, hBytes, hLook, r.target, r.writable,
    r.offset, rel.fileSystem ▸ r.meta7, hVm, hStor⟩⟩

private theorem bssBackingWritable {h s w addr} (inv : Invariant installed h s w)
    (range : Pid1BssAddress addr) :
    ∃ parent pm pb, s.external.space? ⟨0⟩ = some parent ∧
      parent.mappingAt? addr = some pm ∧ pm.backing = some pb ∧
      pm.kind = .privateAnonymous ∧ pm.permissions.write = true ∧ pb < s.external.backing.nextPage := by
  let bss : Loader.LoadSegment := ⟨6, 0, 0x408000, 0, 0x14c728, 4096⟩
  have member : bss ∈ Qemu.image.loads := List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
  have machine := inv.endpoint.refined.machine
  obtain ⟨parent, pm, pb, space, mapped, back, perms, bound, _⟩ :=
    machine.images.segment member range.2
  rw [show bss.vaddr + (addr - 0x408000) = addr from Nat.add_sub_of_le range.1] at mapped
  have writable : pm.permissions.write = true := by rw [perms]; decide
  have anon : pm.kind = .privateAnonymous :=
    machine.privateWrites.anonymous parent space addr pm mapped writable
  exact ⟨parent, pm, pb, space, mapped, back, anon, writable, bound⟩

/-- Lightweight snapshot of PID 1's BSS mapping in space 0, preserved across `ReadBssRel`,
`queuedState`, and `resumeKernel`. -/
structure BssSpaceReady (k : KernelData) : Prop where
  cur : k.current = some pid1
  task : ∃ t, k.task? pid1 = some t ∧ t.space = ⟨0⟩
  space : ∃ (sp : AddressSpace), k.space? ⟨0⟩ = some sp ∧
    (∀ x, Pid1BssAddress x → ∃ pm pb, sp.mappingAt? x = some pm ∧
      pm.backing = some pb ∧ pm.kind = .privateAnonymous ∧ pm.permissions.write = true ∧ pb < k.backing.nextPage) ∧
    (∀ (q1 q2 : Nat) pb, (sp.pages[q1]?).bind (fun pg : AddressSpace.Page => pg.backing) = some pb →
      (sp.pages[q2]?).bind (fun pg : AddressSpace.Page => pg.backing) = some pb → q1 = q2)

theorem BssSpaceReady.of_inv {h s w} (inv : Invariant installed h s w)
    (cur : s.external.current = some pid1) : BssSpaceReady s.external := by
  have mach := inv.endpoint.refined.machine
  obtain ⟨t, ht, _, _, _⟩ := inv.endpoint.pid1Process.task
  have tsp : t.space = ⟨0⟩ := mach.images.taskSpace t ht
  obtain ⟨sp0, _, _, hsp0, _, _, _, _, _⟩ := bssBackingWritable inv (addr := 0x408000) (by unfold Pid1BssAddress; omega)
  refine ⟨cur, ⟨t, ht, tsp⟩, ⟨sp0, hsp0, ?_, (mach.backingPages sp0 hsp0).unique⟩⟩
  intro x hx
  obtain ⟨sp', pm, pb, hsp', hmap, hback, hkind, hwr, hlt⟩ := bssBackingWritable inv hx
  obtain rfl := Option.some.inj (hsp0.symm.trans hsp')
  exact ⟨pm, pb, hmap, hback, hkind, hwr, hlt⟩

theorem BssSpaceReady.of_resumeKernel {h s w} {k : KernelData} {task : Task} {entry : SyscallEntry}
    (inv : Invariant installed h s w)
    (hSp : k.spaces = s.external.spaces) (hNp : k.backing.nextPage = s.external.backing.nextPage)
    (hTsp : task.space = ⟨0⟩) :
    BssSpaceReady (resumeKernel k task entry) := by
  have mach := inv.endpoint.refined.machine
  obtain ⟨sp0, _, _, hsp0, _, _, _, _, _⟩ := bssBackingWritable inv (addr := 0x408000) (by unfold Pid1BssAddress; omega)
  refine ⟨rfl, ⟨{task with phase := .syscall entry}, by simp [resumeKernel, task?_setTask], hTsp⟩,
    ⟨sp0, by simpa only [resumeKernel, KernelData.space?, KernelData.setTask, hSp] using hsp0, ?_,
    (mach.backingPages sp0 hsp0).unique⟩⟩
  intro x hx
  obtain ⟨sp', pm, pb, hsp', hmap, hback, hkind, hwr, hlt⟩ := bssBackingWritable inv hx
  obtain rfl := Option.some.inj (hsp0.symm.trans hsp')
  exact ⟨pm, pb, hmap, hback, hkind, hwr, by simpa only [resumeKernel, KernelData.setTask, hNp] using hlt⟩

private theorem writeByte_read_omit_page {sp : AddressSpace} {b : BackingStore} {x pb off : Nat}
    {v : UInt8} (homit : ∀ a, VM.backingPage sp a ≠ some pb) (hoff : off < BackingStore.pageSize) :
    (sp.writeByte b x v).read pb off = b.read pb off := by
  unfold AddressSpace.writeByte
  cases res : sp.resolve x with
  | none => rfl
  | some tup =>
    rcases tup with ⟨m, p, o⟩
    unfold AddressSpace.resolve at res
    cases mapped : sp.mappingAt? x with
    | none => simp [mapped] at res
    | some mapping =>
      cases backed : mapping.backing with
      | none => simp [mapped, backed] at res
      | some bp =>
        simp only [mapped, backed, Option.bind_some] at res
        obtain ⟨_, rfl, rfl⟩ := res
        have hne : p ≠ pb := fun eq => homit x (by simp [VM.backingPage, mapped, backed, eq])
        have ho : x % BackingStore.pageSize < BackingStore.pageSize := Nat.mod_lt _ (by decide)
        simpa [hne] using LinuxUserProofs.Memory.read_write b p (x % BackingStore.pageSize) pb off v ho hoff

private theorem writeBytes_read_omit_page {sp : AddressSpace} {b b' : BackingStore}
    {addr pb off : Nat} {bytes : List UInt8}
    (homit : ∀ a, VM.backingPage sp a ≠ some pb) (hoff : off < BackingStore.pageSize)
    (hw : sp.writeBytes b addr bytes = some b') :
    b'.read pb off = b.read pb off := by
  unfold AddressSpace.writeBytes at hw
  simp only [Option.bind_eq_bind, guard] at hw
  split at hw
  · simp only [Option.bind_some, Option.pure_def, Option.some.injEq] at hw
    subst hw
    have fold : ∀ (l : List (UInt8 × Nat)) (acc : BackingStore),
        (l.foldl (fun acc (byte, i) => sp.writeByte acc (addr + i) byte) acc).read pb off = acc.read pb off := by
      intro l
      induction l with
      | nil => intro acc; rfl
      | cons e rest ih =>
        intro acc
        rw [List.foldl_cons, ih]
        exact writeByte_read_omit_page homit hoff
    exact fold _ b
  · simp [failure] at hw

/-- Any PID-1 `copyToUser` writing into a BSS subrange `[addr, addr + bytes.length) ⊆ [buf, buf + count)`
leaves `copyFilePages` as a no-op and satisfies `ReadBssRel buf count`. -/
theorem bss_copyToUser_rel {k u : KernelData} {buf count addr : Nat} {bytes : List UInt8}
    (ready : BssSpaceReady k) (written : k.copyToUser addr bytes = some u)
    (hSub : ∀ i < bytes.length, Pid1BssAddress (addr + i))
    (hIn : ∀ i < bytes.length, ∃ j < count, addr + i = buf + j) :
    ReadBssRel buf count k u ∧ u.tasks = k.tasks ∧ u.current = k.current := by
  obtain ⟨t, ht, tsp⟩ := ready.task
  obtain ⟨sp, hsp, hbss, huniq⟩ := ready.space
  have hCopyNone : ∀ page, addr / BackingStore.pageSize ≤ page →
      page ≤ (addr + bytes.length - 1) / BackingStore.pageSize → bytes.length ≠ 0 →
      k.copyFilePage ⟨0⟩ page = none := by
    intro page hlo hhi hne0
    let x := max addr (page * BackingStore.pageSize)
    have hxGe : addr ≤ x := Nat.le_max_left _ _
    have hxLt : x < addr + bytes.length := by
      unfold x
      apply Nat.max_lt.mpr
      refine ⟨by omega, ?_⟩
      have hdiv : page * BackingStore.pageSize ≤ ((addr + bytes.length - 1) / BackingStore.pageSize) * BackingStore.pageSize :=
        Nat.mul_le_mul_right _ hhi
      have hle : ((addr + bytes.length - 1) / BackingStore.pageSize) * BackingStore.pageSize ≤ addr + bytes.length - 1 :=
        Nat.div_mul_le_self _ _
      omega
    have hxPage : x / BackingStore.pageSize = page := by
      unfold x
      by_cases h : addr ≤ page * BackingStore.pageSize
      · rw [Nat.max_eq_right h, Nat.mul_div_cancel _ (by decide)]
      · rw [Nat.max_eq_left (by omega)]
        have h1 : page ≤ addr / BackingStore.pageSize := by
          unfold BackingStore.pageSize at h ⊢; omega
        omega
    obtain ⟨pm, pb, hmap, _, hkind, _, _⟩ := hbss x (by
      have := hSub (x - addr) (by omega)
      rwa [Nat.add_sub_of_le hxGe] at this)
    unfold KernelData.copyFilePage
    simp only [hsp, Option.bind_some]
    unfold AddressSpace.copyFilePage
    have hmp : sp.mapping? page = some pm := by
      simpa [AddressSpace.mappingAt?, hxPage] using hmap
    simp [hmp, hkind]
  have hCopyId : k.copyFilePages ⟨0⟩ addr bytes.length = k := by
    unfold KernelData.copyFilePages
    split
    · rfl
    · rename_i hne0
      have hgo : ∀ n page, addr / BackingStore.pageSize ≤ page →
          page + n ≤ (addr + bytes.length - 1) / BackingStore.pageSize + 1 →
          KernelData.copyFilePages.go ⟨0⟩ k page n = k := by
        intro n
        induction n with
        | zero => intro page _ _; rfl
        | succ n ih =>
          intro page hlo hhi
          simp only [KernelData.copyFilePages.go]
          split
          · rfl
          · split
            · rfl
            · split
              · rfl
              · rw [hCopyNone page hlo (by omega) (by simpa using hne0)]
                exact ih (page + 1) (by omega) (by omega)
      have hSpan : BackingStore.pagesSpanned addr bytes.length =
          (addr + bytes.length - 1) / BackingStore.pageSize - addr / BackingStore.pageSize + 1 := by
        unfold BackingStore.pagesSpanned; simp [hne0]
      exact hgo _ _ (Nat.le_refl _) (by
        rw [hSpan]
        change addr / BackingStore.pageSize +
          ((addr + bytes.length - 1) / BackingStore.pageSize - addr / BackingStore.pageSize + 1) ≤ _
        dsimp only [KernelData.pageSize, BackingStore.pageSize]; omega)
  unfold KernelData.copyToUser at written
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at written
  obtain ⟨task, hcurT, spMid, hcurSp, b', hw, rfl⟩ := written
  have hcurT' : k.task? pid1 = some task := by simpa [KernelData.currentTask?, ready.cur] using hcurT
  obtain rfl := Option.some.inj (ht.symm.trans hcurT')
  rw [tsp, hCopyId] at hcurSp hw ⊢
  have hspEq : spMid = sp := by
    have : k.space? ⟨0⟩ = some spMid := by
      simpa [KernelData.currentSpace?, KernelData.currentTask?, ready.cur, ht, tsp] using hcurSp
    exact Option.some.inj (this.symm.trans hsp)
  obtain rfl := hspEq.symm
  have hnp : b'.nextPage = k.backing.nextPage := LinuxUserProofs.VM.writeBytes_nextPage hw
  refine ⟨⟨fun t0 ht0 => ⟨t0, ht0, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hnp, ?_, ?_⟩, rfl, rfl⟩
  · intro a hBss hAway
    obtain ⟨pm0, pb0, hmap0, hback0, _, _, _⟩ := hbss a hBss
    have huser : AddressSpace.isUserAddress a = true :=
      decide_eq_true (show a < 2^47 - 4096 by unfold Pid1BssAddress at hBss; omega)
    have hlocA : LinuxUserProofs.Memory.location sp a = some (pb0, a % BackingStore.pageSize) :=
      LinuxUserProofs.Memory.location_of_mapping sp a pm0 pb0 hmap0 hback0
    have hbyte : LinuxUserProofs.Memory.byte sp b' a = LinuxUserProofs.Memory.byte sp k.backing a := by
      apply VM.byte_writeBytes_other hw
      intro i hi place hlocX hlocEq
      rw [hlocA] at hlocEq
      obtain rfl : place = (pb0, a % BackingStore.pageSize) := (Option.some.inj hlocEq).symm
      obtain ⟨j, hj, hij⟩ := hIn i hi
      have hne : a ≠ addr + i := fun eq => hAway j hj (eq.trans hij)
      unfold LinuxUserProofs.Memory.location AddressSpace.resolve at hlocX
      cases hmX : sp.mappingAt? (addr + i) with
      | none => simp [hmX] at hlocX
      | some mX =>
        cases hbX : mX.backing with
        | none => simp [hmX, hbX] at hlocX
        | some pbX =>
          simp only [hmX, hbX, Option.bind_some, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hlocX
          obtain ⟨rfl, hmod⟩ := hlocX
          by_cases hdiv : (addr + i) / BackingStore.pageSize = a / BackingStore.pageSize
          · exact hne (by unfold BackingStore.pageSize at hdiv hmod; omega)
          · have atX : (sp.pages[(addr + i) / BackingStore.pageSize]?).bind (·.backing) = some pbX := by
              unfold AddressSpace.mappingAt? AddressSpace.mapping? at hmX
              simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hmX
              obtain ⟨d, hd, ⟨_, _, _, rfl⟩⟩ := hmX
              rw [Std.TreeMap.get?_eq_getElem?] at hd; rw [hd]; exact hbX
            have atA : (sp.pages[a / BackingStore.pageSize]?).bind (·.backing) = some pbX := by
              unfold AddressSpace.mappingAt? AddressSpace.mapping? at hmap0
              simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hmap0
              obtain ⟨d, hd, ⟨_, _, _, rfl⟩⟩ := hmap0
              rw [Std.TreeMap.get?_eq_getElem?] at hd; rw [hd]; exact hback0
            exact hdiv (huniq _ _ _ atX atA)
    have hreadB : b'.read pb0 (a % BackingStore.pageSize) = k.backing.read pb0 (a % BackingStore.pageSize) := by
      simpa [LinuxUserProofs.Memory.byte, hlocA] using hbyte
    unfold gateByteData
    have ht' : {k with backing := b'}.task? pid1 = some t := ht
    have hsp' : {k with backing := b'}.space? t.space = some sp := by rw [tsp]; exact hsp
    have hspK : k.space? t.space = some sp := by rw [tsp]; exact hsp
    simp only [ht', ht, hsp', hspK, huser, ↓reduceIte, bind, Option.bind]
    by_cases ok : pm0.permissions.allows .read = true
    · simp only [AddressSpace.readByte?, AddressSpace.resolve, hmap0, hback0, Option.bind_some, Option.map_some, ok, ↓reduceIte, bind, Option.bind]
      exact congrArg some hreadB
    · simp [AddressSpace.readByte?, AddressSpace.resolve, hmap0, hback0, ok]
  · intro p hunm off hoff
    exact writeBytes_read_omit_page (fun a => hunm sp hsp a) hoff hw

end ProvableZdr.Gate.Proof.Receive
