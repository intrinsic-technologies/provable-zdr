import ProvableZdr.Llama2c.ReadCheckpoint.Mmap.Placement
import ProvableZdr.Llama2c.ReadCheckpoint.Mmap.FilePage

namespace ProvableZdr.Llama2c.ReadCheckpoint.Mmap
open LinuxUser LinuxUserProofs LinuxUser.Syscalls.Memory LinuxUserProofs.Memory.Regions
open ProvableZdr.Spec.Llama2c

def installed (k : KernelData) (space : AddressSpaceId) (file : FileId) (base fd : BitVec 64) :=
  (Mmap.installFile k space (arguments fd) file base.toNat false ⟨0,Nat.zero_le _⟩).kernel

private theorem readPermission {mp : AddressSpace.Mapping} {page : Nat}
    (back : mp.backing = some page) (read : mp.permissions.read = true) :
    mp.pagePermissions.allows .read = true := by
  cases hk : mp.kind <;> cases hs : mp.fileState <;>
    simp [AddressSpace.Mapping.pagePermissions, back, hk, hs, AddressSpace.Permissions.allows, read]

/-- Every byte of the checkpoint is readable from the backing page for its
actual file index. This includes the partial final page. -/
theorem installedBytes {k : KernelData} {t : Task} {sp file pages base fd}
    (cur : k.currentTask? = some t) (found : k.space? t.space = some sp)
    (valid : Basic.Space.RegionsOk sp) (place : Placement sp base)
    (known : k.fileSystem.contents.get? file = some (.known ckptLen pages))
    (dense : ∀ i < BackingStore.pageCount ckptLen, (pages.get? i).isSome = true) :
    Readable (installed k t.space file base fd) base ckptLen ∧
    ∀ i < ckptLen, ∃ mp page, (Memory.space (installed k t.space file base fd)).mappingAt? (base.toNat+i) = some mp ∧
      mp.backing = some page ∧ pages.get? (i / BackingStore.pageSize) = some page := by
  let first := base.toNat / BackingStore.pageSize
  let a := arguments fd
  let reg : AddressSpace.Region := {
    pageCount := Syscalls.Memory.Range.pageCount lengthWord
    permissions := a.permissions
    kind := Mmap.fileKind a false ⟨file,0⟩ }
  let add := fun (s : AddressSpace) => s.mapRegion first reg (fun _ => {backing := none})
  let placed := k.modifySpace t.space add
  have selected : placed.space? t.space = some (add sp) := by
    change (k.spaces.modify t.space add)[t.space]? = some _
    rw [Std.TreeMap.getElem?_modify_self, show k.spaces[t.space]? = some sp from found]
    rfl
  have actual : installed k t.space file base fd = placed.syncFile file := by
    simp only [installed, Mmap.installFile, Mmap.mapFilePages, Syscalls.Effect.returning,
      Nat.zero_mul, KernelData.copyFilePages, ↓reduceIte]
    rw [show (arguments fd).offset.toNat / BackingStore.pageSize = 0 from by change 0 / 4096 = 0; decide]
    rfl
  have each (i : Nat) (bound : i < ckptLen) :
      ∃ mp page, (Memory.space (placed.syncFile file)).mappingAt? (base.toNat+i) = some mp ∧
        mp.backing = some page ∧ pages.get? (i / BackingStore.pageSize) = some page ∧ mp.permissions.read = true := by
    let q := (base.toNat+i) / BackingStore.pageSize
    have aligned := place.aligned
    have count : BackingStore.pageCount ckptLen = 1748133 := by decide
    have size : ckptLen = 7160348928 := by decide
    have delta : q - first = i / BackingStore.pageSize := by
      dsimp [q, first, BackingStore.pageSize]; omega
    have idx : i / BackingStore.pageSize < BackingStore.pageCount ckptLen := by
      rw [count]; unfold BackingStore.pageSize; omega
    have inPages : first ≤ q ∧ q < first + reg.pageCount := by
      change base.toNat / 4096 ≤ (base.toNat+i)/4096 ∧ (base.toNat+i)/4096 < base.toNat / 4096 + 1748133
      omega
    have mapped : (add sp).mapping? q = some (reg.mapping (q-first) {backing := none}) := by
      rw [←get?_mappings, mapRegion_mapping _ _ _ _ _ valid.1 valid.2, ite_eq_left inPages]
    have kind : (reg.mapping (q-first) {backing := none}).kind = .privateFile ⟨file,i / BackingStore.pageSize⟩ := by
      rw [delta]
      simp [reg, a, arguments, AddressSpace.Region.mapping, Mmap.fileKind, Mmap.sharesFile,
        Mmap.Arguments.mappingType, Mmap.Arguments.MAP_TYPE, Mmap.Arguments.MAP_SHARED,
        Mmap.Arguments.MAP_SHARED_VALIDATE, AddressSpace.BackingKind.advance]
    obtain ⟨page,hp⟩ := Option.isSome_iff_exists.mp (dense _ idx)
    obtain ⟨mp,hit,back,perm⟩ := syncPage (k := placed) (by exact cur) selected mapped kind rfl known dense idx hp
    exact ⟨mp,page,hit,back,hp,by rw [perm]; exact (by decide : (arguments 0).permissions.read = true)⟩
  rw [actual]
  refine ⟨⟨?_,?_⟩,?_⟩
  · have low := place.low
    have width : ckptLen ≤ Syscalls.Memory.Range.byteLength lengthWord := by decide
    omega
  · intro i hi
    obtain ⟨mp,page,hit,back,_,read⟩ := each i hi
    exact ⟨mp, hit, readPermission back read⟩
  · intro i hi
    obtain ⟨mp,page,hit,back,hp,_⟩ := each i hi
    exact ⟨mp,page,hit,back,hp⟩

/-- The two allocator-facing guarantees at a successful initial file installation. -/
theorem installHandoff {k : KernelData} {t : Task} {sp file pages base fd E H}
    (cur : k.currentTask? = some t) (found : k.space? t.space = some sp)
    (valid : Basic.Space.RegionsOk sp) (place : Placement sp base)
    (heap : Mallocng.HeapInv E k H)
    (known : k.fileSystem.contents.get? file = some (.known ckptLen pages))
    (dense : ∀ i < BackingStore.pageCount ckptLen, (pages.get? i).isSome = true)
    (first : ∀ x, outside base x → ∀ m pg, sp.mappingAt? x = some m → m.kind.filePage? = some pg → pg.file ≠ file) :
    Kept (installed k t.space file base fd) H base ∧
    Mallocng.RangesMapped (installed k t.space file base fd) E.foreign ∧
    ∀ r ∈ E.foreign, Basic.Space.Covers (outside base) r.1 r.2 := by
  have current : Memory.space k = sp := by simp [Memory.space, KernelData.currentSpace?, cur, found]
  have p : Placement (Memory.space k) base := current ▸ place
  have frame := Basic.Space.mmapFileRO cur found valid known dense base.toNat lengthWord fd first
  have preserve := p.foreignOutside heap
  exact ⟨⟨fun r hr => p.heapApart heap hr, (installedBytes cur found valid place known dense).1⟩,
    foreignAfterFrame heap.2.2.foreignMapped preserve frame, preserve⟩

end ProvableZdr.Llama2c.ReadCheckpoint.Mmap
