import ProvableZdr.Llama2c.Basic.Space.Budget
import ProvableZdr.Llama2c.ReadCheckpoint.Mmap.Mapping

namespace ProvableZdr.Llama2c.ReadCheckpoint.Mmap
open X86Proofs LinuxUser LinuxUserProofs LinuxUser.Syscalls.Memory
open ProvableZdr.Spec.Llama2c
open LinuxUserProofs.Memory.Regions

theorem installOnlySpaces {k : KernelData} {file pages} (id : AddressSpaceId) (base fd : BitVec 64)
    (known : k.fileSystem.contents.get? file = some (.known ckptLen pages))
    (dense : ∀ i < BackingStore.pageCount ckptLen, (pages.get? i).isSome = true) :
    { installed k id file base fd with spaces := k.spaces } = k := by
  let a := arguments fd
  let reg : AddressSpace.Region := {
    pageCount := Syscalls.Memory.Range.pageCount a.length
    permissions := a.permissions
    kind := Mmap.fileKind a false ⟨file,a.offset.toNat / BackingStore.pageSize⟩ }
  let mapped := k.modifySpace id fun sp =>
    sp.mapRegion (base.toNat / BackingStore.pageSize) reg (fun _ => {backing := none})
  have out : installed k id file base fd = mapped.syncFile file := by
    simp only [installed, Mmap.installFile, Mmap.mapFilePages, Syscalls.Effect.returning,
      Nat.zero_mul, KernelData.copyFilePages, ↓reduceIte]
    rfl
  have same := syncOnlySpaces (k := mapped) known dense
  have back := congrArg (fun state : KernelData => {state with spaces := k.spaces}) same
  rw [out]
  exact back

private theorem syncRegions {k : KernelData} {file sz pages} {id : AddressSpaceId} {s : AddressSpace}
    (known : k.fileSystem.contents.get? file = some (.known sz pages))
    (dense : ∀ i < BackingStore.pageCount sz, (pages.get? i).isSome = true)
    (sel : k.space? id = some s) :
    ∃ out, (k.syncFile file).space? id = some out ∧ out.regions = s.regions ∧ out.programBreak = s.programBreak := by
  unfold KernelData.syncFile
  dsimp only
  split
  · exact ⟨s,sel,rfl,rfl⟩
  · rw [noHoles known dense,known]
    change ∃ out : AddressSpace, (k.spaces.map _)[id]? = some out ∧ out.regions = s.regions ∧ out.programBreak = s.programBreak
    rw [Std.TreeMap.getElem?_map,show k.spaces[id]?=some s from sel]
    exact ⟨_,rfl,rfl,rfl⟩

/-- Installing the read-only file mapping preserves the program break, adds no
    writable data pages, and leaves the region table ordered. -/
theorem installedRegions {k : KernelData} {file pages} {id : AddressSpaceId} {sp : AddressSpace}
    (base fd : BitVec 64) (found : k.space? id = some sp)
    (known : k.fileSystem.contents.get? file = some (.known ckptLen pages))
    (dense : ∀ i < BackingStore.pageCount ckptLen, (pages.get? i).isSome = true)
    : ∃ sp', (installed k id file base fd).space? id = some sp' ∧ (Basic.Space.RegionsOk sp → Basic.Space.RegionsOk sp') ∧
      sp'.programBreak = sp.programBreak ∧ Basic.Space.Budget.wp sp' ≤ Basic.Space.Budget.wp sp := by
  let a := arguments fd
  let reg : AddressSpace.Region := {
    pageCount := Syscalls.Memory.Range.pageCount a.length
    permissions := a.permissions
    kind := Mmap.fileKind a false ⟨file,a.offset.toNat / BackingStore.pageSize⟩ }
  let add := fun (s : AddressSpace) => s.mapRegion (base.toNat / BackingStore.pageSize) reg (fun _ => {backing := none})
  let mapped := k.modifySpace id add
  have out : installed k id file base fd = mapped.syncFile file := by
    simp only [installed,Mmap.installFile,Mmap.mapFilePages,Syscalls.Effect.returning,
      Nat.zero_mul,KernelData.copyFilePages,↓reduceIte]
    rfl
  have sel : mapped.space? id = some (add sp) := by
    change (k.spaces.modify id add)[id]? = some _
    rw [Std.TreeMap.getElem?_modify_self,show k.spaces[id]?=some sp from found]
    rfl
  obtain ⟨s,hit,tab,brk⟩ := syncRegions (k:=mapped) known dense sel
  refine ⟨s,out ▸ hit,?_,brk.trans ?_,?_⟩
  · intro valid
    unfold Basic.Space.RegionsOk
    rw [tab]
    exact ⟨mapRegion_regions_positive _ _ _ _ valid.1 valid.2,mapRegion_regions_ordered _ _ _ _ valid.1 valid.2⟩
  · dsimp only [add]
    unfold AddressSpace.mapRegion
    split
    · rfl
    · unfold AddressSpace.unmapPages
      split <;> rfl
  · have wp := Basic.Space.Budget.wp_mapRegion_le sp (base.toNat / BackingStore.pageSize) reg (fun _ => {backing := none})
    have zero : Basic.Space.Budget.dp reg = 0 := by
      have wr : reg.permissions.write = false := by
        change (protectionPermissions 1).write = false
        decide
      simp [Basic.Space.Budget.dp,wr]
    rw [zero,Nat.add_zero] at wp
    rw [Basic.Space.Budget.wp_eq,tab,← Basic.Space.Budget.wp_eq]
    exact wp

/-- The installation keeps the address space it installs into. -/
theorem installedSpace {k : KernelData} {file pages} {id : AddressSpaceId} {sp : AddressSpace}
    (base fd : BitVec 64) (found : k.space? id = some sp)
    (known : k.fileSystem.contents.get? file = some (.known ckptLen pages))
    (dense : ∀ i < BackingStore.pageCount ckptLen, (pages.get? i).isSome = true) :
    ∃ sp', (installed k id file base fd).space? id = some sp' := by
  obtain ⟨out,hit,_⟩ := installedRegions base fd found known dense
  exact ⟨out,hit⟩

theorem backingOfSpaces {k k' : KernelData} (h : { k' with spaces := k.spaces } = k) :
    k'.backing = k.backing := by
  rw [← h]

/-- The machine's byte load after mmap is the byte of the original file. -/
theorem installedByte {k : KernelData} {t : Task} {sp file pages base fd}
    (cur : k.currentTask? = some t) (found : k.space? t.space = some sp)
    (valid : Basic.Space.RegionsOk sp) (place : Placement sp base)
    (known : k.fileSystem.contents.get? file = some (.known ckptLen pages))
    (dense : ∀ i < BackingStore.pageCount ckptLen, (pages.get? i).isSome = true)
    (i : Nat) (hi : i < ckptLen) :
    memByte (installed k t.space file base fd) (base + BitVec.ofNat 64 i) =
      FileContents.byte pages k.backing i := by
  obtain ⟨read,bytes⟩ := installedBytes (fd := fd) cur found valid place known dense
  obtain ⟨mp,page,mapped,back,hp⟩ := bytes i hi
  have address := toNat_add_ofNat read.1 hi
  have store := backingOfSpaces (k := k) (k' := installed k t.space file base fd)
    (installOnlySpaces t.space base fd known dense)
  rw [memByte_kernel _ _ (by rw [address]; have := read.1; omega), address]
  have off : (base.toNat + i) % BackingStore.pageSize = i % BackingStore.pageSize := by
    have align := place.aligned; unfold BackingStore.pageSize; omega
  simp only [Memory.byte, Memory.location, AddressSpace.resolve, mapped, Option.bind_some, back,
    Option.map_some, FileContents.byte, hp, store, off]

/-- The release text already has a mapped byte below the checkpoint length.
Consequently a successful nonfixed mapping starts above that text byte. -/
theorem Placement.aboveText {sp base} (place : Placement sp base)
    (text : sp.mappingAt? 0x400000 ≠ none) : 0x400000 < base.toNat := by
  have length : ckptLen = 7160348928 := by decide
  have out := place.oldOutside text
  by_cases below : base.toNat ≤ 0x400000
  · exact (place.inside below (by omega) out).elim
  · omega

end ProvableZdr.Llama2c.ReadCheckpoint.Mmap
