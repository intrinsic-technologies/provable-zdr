import ProvableZdr.Gate.Contracts.Wire.Store

namespace ProvableZdr.Gate.Proof.GateCase
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs X86 X86Proofs X86.UserProcess

abbrev storeAll (space : AddressSpace) (b : BackingStore) (xs : List (Nat × UInt8)) :=
  xs.foldl (fun back x => LinuxUserProofs.Memory.writeByte space back x.1 x.2) b

private theorem storedFile {space : AddressSpace} (b : BackingStore) (xs : List (Nat × UInt8))
    (page off : Nat) (bound : off < BackingStore.pageSize)
    (away : ∀ x ∈ xs, ∀ loc, LinuxUserProofs.Memory.location space x.1 = some loc → loc.1 ≠ page) :
    (storeAll space b xs).read page off = b.read page off := by
  induction xs generalizing b with
  | nil => rfl
  | cons x xs ih =>
    change (storeAll space (LinuxUserProofs.Memory.writeByte space b x.1 x.2) xs).read page off = _
    rw [ih _ (fun y mem => away y (List.mem_cons_of_mem _ mem))]
    unfold LinuxUserProofs.Memory.writeByte
    cases loc : LinuxUserProofs.Memory.location space x.1 with
    | none => rfl
    | some pair =>
      have different := away x List.mem_cons_self pair loc
      have pos := LinuxUserProofs.Memory.location_offset_eq _ _ _ loc
      rw [LinuxUserProofs.Memory.read_write _ _ _ _ _ _ (pos ▸ Nat.mod_lt _ (by decide)) bound]
      simp [different]

private theorem storedByte {space : AddressSpace} (sep : CryptoBridge.SeparateBacking space)
    (xs : List (Nat × UInt8)) (back : BackingStore) (addr : Nat)
    (away : ∀ x ∈ xs, x.1 ≠ addr) :
    space.readByte? (storeAll space back xs) .read addr = space.readByte? back .read addr := by
  induction xs generalizing back with
  | nil => rfl
  | cons x xs ih =>
    change space.readByte? (storeAll space (LinuxUserProofs.Memory.writeByte space back x.1 x.2) xs) .read addr = _
    rw [ih _ (fun y hy => away y (List.mem_cons_of_mem _ hy))]
    have same := LinuxUserProofs.Memory.byte_writeByte_of_location_ne space back x.1 x.2 addr
      (fun c w r => away x List.mem_cons_self (sep _ _ _ w r))
    unfold LinuxUserProofs.Memory.byte LinuxUserProofs.Memory.location at same
    cases res : space.resolve addr with
    | none => simp [AddressSpace.readByte?, res]
    | some loc =>
      rcases loc with ⟨m,p,o⟩
      simp only [res, Option.map_some] at same
      simp [AddressSpace.readByte?, res, same]

private theorem prefixFrame {space : AddressSpace} {a b : BackingStore} (addr len : Nat)
    (read : ∀ j < len, space.readByte? a .read (addr+j) = space.readByte? b .read (addr+j)) :
    (space.readPrefix a .read addr len).bytes = (space.readPrefix b .read addr len).bytes := by
  induction len generalizing addr with
  | zero => rfl
  | succ n ih =>
    have first := read 0 (Nat.zero_lt_succ _)
    simp only [Nat.add_zero] at first
    have next := ih (addr+1) (fun j hj => by simpa only [Nat.add_assoc,Nat.add_comm 1 j] using read (j+1) (by omega))
    simp only [AddressSpace.readPrefix,first]
    split
    · rfl
    · split <;> simp_all

/-- Reduce the readbacks of an evaluated store to its virtual byte footprint.
Writable gate pages are disjoint from inode backing pages, and distinct virtual
addresses in the reached address space have distinct backing locations. -/
theorem StoreReads.of_bytes {h s w u sp} (inv : Invariant installed h s w)
    (active : gateUser s) (vm : s.external.space? ⟨0⟩ = some sp) (xs : List (Nat × UInt8))
    (frame : u.external = {s.external with backing := storeAll sp s.external.backing xs})
    (writable : ∀ x ∈ xs, ∃ m, sp.mappingAt? x.1 = some m ∧ m.permissions.write = true)
    (scalarAway : ∀ x ∈ xs, ∀ j < 32, x.1 ≠ 0x451040 + j)
    (terminalAway : (Control.AtPause s ∨ ∃ e ∈ h, Control.AtPause e.before) →
      ∀ x ∈ xs, ∀ a, ByteScrub.terminal.dst.toNat ≤ a →
      a < ByteScrub.terminal.dst.toNat + ByteScrub.terminal.count → x.1 ≠ a) : StoreReads h s u := by
  have m := inv.endpoint.refined.machine
  obtain ⟨task,_,sid⟩ := m.user active
  have taskAt : s.external.task? pid1 = some task.task := Option.get_mem task.present
  have sep := m.separateBacking _ vm
  constructor
  · intro page mem off bound
    rw [frame]
    apply storedFile _ _ _ _ bound
    intro x used cell loc
    obtain ⟨mapping,found,perm⟩ := writable x used
    cases back : mapping.backing with
    | none => simp [LinuxUserProofs.Memory.location,AddressSpace.resolve,found,back] at loc
    | some bp =>
      simp [LinuxUserProofs.Memory.location,AddressSpace.resolve,found,back] at loc
      subst cell
      intro eq
      exact m.privateWrites.disjoint _ vm _ _ _ found perm back (by change bp = page at eq; simpa only [eq] using mem)
  · intro space found seg member ro off bound
    cases Option.some.inj (vm.symm.trans found)
    rw [frame]
    apply storedByte sep
    intro x used hit
    obtain ⟨mapping,found,perm⟩ := writable x used
    have sizes : ∀ seg ∈ Qemu.image.loads, seg.filesz ≤ seg.memsz := by decide +kernel
    obtain ⟨_,other,_,atSpace,atByte,_,permissions,_,_⟩ :=
      m.images.segment member (Nat.lt_of_lt_of_le bound (sizes seg member))
    cases Option.some.inj (atSpace.symm.trans vm)
    rw [hit] at found
    cases Option.some.inj (found.symm.trans atByte)
    rw [permissions,ro] at perm
    contradiction
  · unfold memory
    rw [frame]
    simp only [KernelData.task?] at taskAt ⊢
    simp only [KernelData.space?] at vm ⊢
    simp only [taskAt,bind,Option.bind,sid,vm]
    rw [prefixFrame 0x451040 32 (fun j hj => storedByte sep xs _ _ (fun x used => scalarAway x used j hj))]
  · intro seen a lo hi
    unfold Control.gateByte
    rw [frame]
    simp only [KernelData.task?] at taskAt ⊢
    simp only [KernelData.space?] at vm ⊢
    simp only [taskAt,bind,Option.bind,sid,vm]
    rw [storedByte sep xs _ _ (fun x used => terminalAway seen x used a lo hi)]

/-- The actual evaluated writes at a selected instruction in its lifted block. -/
def writesAt (pc : BitVec 64) (s : KernelState) {n : Nat} :
    X86Proofs.VM.Body KernelData n → List Write
  | .terminate _ => []
  | .letOp op _ tail =>
    match op with
    | .exec addr _ eff _ => if pc = addr then (eff s).writes else writesAt pc s tail
    | _ => writesAt pc s tail

private def wordBytes {n : Nat} (addr : BitVec 64) (value : BitVec n) :=
  (List.range (n / 8)).map fun i =>
    ((addr + BitVec.ofNat 64 i).toNat, UInt8.ofNat (value.toNat >>> (8*i)))

private theorem storeWord {n : Nat} (k : KernelData) (addr : BitVec 64) (value : BitVec n) :
    memStore k addr value = {k with backing := storeAll (LinuxUserProofs.Memory.space k) k.backing (wordBytes addr value)} := by
  unfold memStore wordBytes storeAll
  rw [List.foldl_map]
  generalize List.range (n / 8) = indices
  induction indices generalizing k with
  | nil => rfl
  | cons i rest ih =>
    simp only [List.foldl_cons]
    rw [ih]
    have one (a : BitVec 64) (v : UInt8) : Machine.PhysicalMemory.write k a v =
      {k with backing := LinuxUserProofs.Memory.writeByte (LinuxUserProofs.Memory.space k) k.backing a.toNat v} :=
      LinuxUserProofs.Memory.writeByte_eq k a.toNat v
    rw [one]
    rfl

theorem StoreReads.of_gateBss_word {h s w u n} (inv : Invariant installed h s w)
    (active : gateUser s) (addr : BitVec 64) (value : BitVec n)
    (frame : u.external = memStore s.external addr value)
    (lo : 0x408000 ≤ addr.toNat) (hi : addr.toNat + n / 8 ≤ 0x554728)
    (scalar : addr.toNat + n / 8 ≤ 0x451040 ∨ 0x451060 ≤ addr.toNat)
    (beforePause : ¬(Control.AtPause s ∨ ∃ e ∈ h, Control.AtPause e.before)) : StoreReads h s u := by
  let ctl := inv.endpoint.refined.machine
  obtain ⟨_,_,_,sp,_,vm,_⟩ := ctl.images.source
  obtain ⟨task,_,sid⟩ := ctl.user active
  have taskAt : s.external.task? pid1 = some task.task := Option.get_mem task.present
  have selected : LinuxUserProofs.Memory.space s.external = sp := by
    simp [LinuxUserProofs.Memory.space,KernelData.currentSpace?,KernelData.currentTask?,active.1,taskAt,sid,vm]
  rw [storeWord,selected] at frame
  have range {x} (used : x ∈ wordBytes addr value) :
      addr.toNat ≤ x.1 ∧ x.1 < addr.toNat + n/8 := by
    obtain ⟨i,mem,rfl⟩ := List.mem_map.mp used
    have bound := List.mem_range.mp mem
    have small : i < 2^64 := by omega
    have sum : addr.toNat + i < 2^64 := by omega
    simp only [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt small,Nat.mod_eq_of_lt sum]
    omega
  apply StoreReads.of_bytes inv active vm _ frame
  · intro x used
    obtain ⟨lower,upper⟩ := range used
    let bss : Loader.LoadSegment := ⟨6,0,0x408000,0,0x14c728,4096⟩
    have inside : bss ∈ Qemu.image.loads := List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
    have off : x.1 - 0x408000 < bss.memsz := by change _ < 0x14c728; omega
    obtain ⟨_,mapping,_,found,atByte,_,perm,_,_⟩ := ctl.images.segment inside off
    cases Option.some.inj (found.symm.trans vm)
    have eq : bss.vaddr + (x.1 - 0x408000) = x.1 := by change 0x408000 + _ = _; omega
    exact ⟨mapping,eq ▸ atByte,perm ▸ (by decide)⟩
  · intro x used j bound
    obtain ⟨lower,upper⟩ := range used
    omega
  · intro seen
    exact (beforePause seen).elim

/-- Read a disjoint range in PID 1 after the actual word write, including
the session phase tag retained by the initialization store. -/
theorem memory_of_memStore_away {h s w u n} (inv : Invariant installed h s w)
    (active : gateUser s) {addr : BitVec 64} {val : BitVec n}
    (frame : u.external = memStore s.external addr val) {base len : Nat}
    (away : ∀ i < n / 8, ∀ j < len, (addr + BitVec.ofNat 64 i).toNat ≠ base + j) :
    memory u pid1 base len = memory s pid1 base len := by
  have machine := inv.endpoint.refined.machine
  obtain ⟨_,_,_,sp,_,vm,_⟩ := machine.images.source
  obtain ⟨task,_,sid⟩ := machine.user active
  have taskAt : s.external.task? pid1 = some task.task := Option.get_mem task.present
  have selected : LinuxUserProofs.Memory.space s.external = sp := by
    simp [LinuxUserProofs.Memory.space,KernelData.currentSpace?,KernelData.currentTask?,active.1,taskAt,sid,vm]
  rw [storeWord,selected] at frame
  have bytes := prefixFrame (space := sp) (a := storeAll sp s.external.backing (wordBytes addr val))
    (b := s.external.backing) base len (fun j hj => storedByte (machine.separateBacking _ vm) _ _ _ (by
      intro x used
      obtain ⟨i,mem,rfl⟩ := List.mem_map.mp used
      exact away i (List.mem_range.mp mem) j hj))
  unfold memory
  rw [frame]
  simp only [KernelData.task?] at taskAt ⊢
  simp only [KernelData.space?] at vm ⊢
  simp only [taskAt,bind,Option.bind,sid,vm,bytes]

end ProvableZdr.Gate.Proof.GateCase
