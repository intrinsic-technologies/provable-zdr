import ProvableZdr.Gate.Contracts.Wire.QueueTables

namespace ProvableZdr.Gate.Contracts.Wire
open Spec Spec.Gate Proof LinuxUser

/-- Reading a byte in this page can resolve a backing page with read permission.
The byte value may change as the receive copies more packets. -/
def ReadablePage (space : AddressSpace) (page : Nat) : Prop :=
  (space.mapping? page).any (fun m => m.permissions.allows .read && m.backing.isSome) = true

private theorem readable_of_write {m : AddressSpace.Mapping} {b : BackingStore}
    (allowed : (m.kernelAllows .write && m.backing.any b.allocated) = true) :
    (m.permissions.allows .read && m.backing.isSome) = true := by
  obtain ⟨access,has⟩ := Bool.and_eq_true_iff.mp allowed
  have w := (Bool.and_eq_true_iff.mp access).1
  change m.permissions.write = true at w
  cases backing : m.backing <;> simp_all [AddressSpace.Permissions.allows]

/-- The page check for a successful writable prefix supplies the mapping,
its write permission and the allocated backing at each address in that prefix. -/
theorem mapping_of_writable_prefix {space : AddressSpace} {b : BackingStore} {a n x : Nat}
    (lo : a ≤ x) (hi : x < a + space.accessiblePrefix b .write a n) :
    ∃ m, space.mappingAt? x = some m ∧ (m.kernelAllows .write && m.backing.any b.allocated) = true := by
  have scan (k start : Nat) (lower : start ≤ x)
      (upper : x < AddressSpace.accessiblePrefix.go space b .write a n start k) :
      ∃ m, space.mappingAt? x = some m ∧ (m.kernelAllows .write && m.backing.any b.allocated) = true := by
    induction k generalizing start with
    | zero => change x < start at upper; omega
    | succ k ih =>
      rw [AddressSpace.accessiblePrefix.go] at upper
      split at upper <;> try omega
      rename_i m present
      split at upper <;> try omega
      rename_i allowed
      by_cases next : min (a+n) ((start/BackingStore.pageSize+1)*BackingStore.pageSize) ≤ x
      · exact ih _ next upper
      · have page : x / BackingStore.pageSize = start / BackingStore.pageSize := by
          simp only [BackingStore.pageSize] at next ⊢; omega
        exact ⟨m,by simpa only [AddressSpace.mappingAt?,page] using present,allowed⟩
  unfold AddressSpace.accessiblePrefix at hi
  split at hi
  · omega
  · apply scan (BackingStore.pagesSpanned a n) a lo
    omega

/-- Every byte in a prefix accepted for writing has a readable page. This uses
the x86 mapping permissions and applies across any number of pages. -/
theorem readablePage_of_writable_prefix {space : AddressSpace} {b : BackingStore} {a n x : Nat}
    (lo : a ≤ x) (hi : x < a + space.accessiblePrefix b .write a n) :
    ReadablePage space (x / BackingStore.pageSize) := by
  obtain ⟨m,found,allowed⟩ := mapping_of_writable_prefix lo hi
  change space.mapping? (x / BackingStore.pageSize) = some m at found
  simpa only [ReadablePage,found,Option.any_some] using readable_of_write allowed

/-- The trace's byte-at-a-time observer reads exactly the requested range when
each address is a user address in a readable page, irrespective of byte values. -/
theorem memory_of_readable_pages {s : KernelState} {tid t space a n}
    (found : s.external.task? tid = some t) (mapped : s.external.space? t.space = some space)
    (pages : ∀ i < n, AddressSpace.isUserAddress (a+i) = true ∧
      ReadablePage space ((a+i) / BackingStore.pageSize)) :
    ∃ bs, memory s tid a n = some bs ∧ bs.size = n := by
  have length : (space.readPrefix s.external.backing .read a n).bytes.length = n := by
    induction n generalizing a with
    | zero => rfl
    | succ n ih =>
      obtain ⟨user,readable⟩ := pages 0 (by omega)
      simp only [Nat.add_zero] at user readable
      unfold ReadablePage at readable
      cases atPage : space.mapping? (a / BackingStore.pageSize) with
      | none => simp [atPage] at readable
      | some m =>
        obtain ⟨perm,backed⟩ : m.permissions.allows .read = true ∧ m.backing.isSome = true := by
          simpa only [atPage,Option.any_some,Bool.and_eq_true] using readable
        obtain ⟨page,hp⟩ := Option.isSome_iff_exists.mp backed
        have suffix := ih (a := a+1) (fun i hi => by
          simpa only [Nat.add_assoc,Nat.add_comm 1 i] using pages (i+1) (by omega))
        simp [AddressSpace.readPrefix,user,AddressSpace.readByte?,AddressSpace.resolve,
          AddressSpace.mappingAt?,atPage,perm,hp,suffix]
  refine ⟨octets (space.readPrefix s.external.backing .read a n).bytes,?_,?_⟩
  · simp [memory,found,mapped,length,guard]
  · simpa [octets,ByteArray.size] using length

/-- Read permission and a backing page in the named task's address space. -/
def MappedRead (k : KernelData) (sid : AddressSpaceId) (page : Nat) : Prop :=
  ∃ space, k.space? sid = some space ∧ ReadablePage space page

def KeepsReadable (k u : KernelData) : Prop :=
  ∀ sid page, MappedRead k sid page → MappedRead u sid page

private theorem setPage_readable {space : AddressSpace} {changed page : Nat} {data : AddressSpace.Page}
    (backed : data.backing.isSome = true) (old : ReadablePage space page) :
    ReadablePage (space.setPage changed data) page := by
  unfold ReadablePage AddressSpace.mapping? at *
  simp only [Std.TreeMap.get?_eq_getElem?,Option.bind_eq_bind,Option.pure_def] at *
  cases entry : space.pages[page]? with
  | none => simp [entry] at old
  | some v =>
    cases region : space.region? page with
    | none => simp [entry,region] at old
    | some pair =>
      obtain ⟨start,r⟩ := pair
      have after : (space.setPage changed data).region? page = some (start,r) := region
      simp only [entry,region,Option.bind_some,Option.any_some,
        AddressSpace.Region.mapping,Bool.and_eq_true] at old
      rw [after]
      simp only [AddressSpace.setPage,Std.TreeMap.getElem?_modify]
      split <;> simp_all [AddressSpace.Region.mapping]

private theorem cow_readable {k u : KernelData} {id page}
    (copied : k.copyFilePage id page = some u) : KeepsReadable k u := by
  unfold KernelData.copyFilePage at copied
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at copied
  obtain ⟨space,lookup,⟨m,backing⟩,cow,rfl⟩ := copied
  have backed : m.backing.isSome = true := by
    unfold AddressSpace.copyFilePage at cow
    split at cow <;> try contradiction
    split at cow <;> try contradiction
    dsimp only [BackingStore.allocate] at cow
    cases cow
    rfl
  intro sid q h
  obtain ⟨sp,atSp,readable⟩ := h
  by_cases eq : id = sid
  · subst sid
    cases Option.some.inj (lookup.symm.trans atSp)
    refine ⟨_,?_,setPage_readable (changed := page) (data := .ofMapping m) backed readable⟩
    simpa [KernelData.modifySpace,KernelData.space?,Std.TreeMap.getElem?_modify,lookup] using
      congrArg (Option.map (fun s : AddressSpace => s.setPage page (.ofMapping m))) lookup
  · refine ⟨sp,?_,readable⟩
    simpa [KernelData.modifySpace,KernelData.space?,Std.TreeMap.getElem?_modify,eq,Ne.symm eq] using atSp

private theorem cowPages_readable (k : KernelData) (sid : AddressSpaceId) (a n) :
    KeepsReadable k (k.copyFilePages sid a n) := by
  have go (k : KernelData) (page count : Nat) :
      KeepsReadable k (KernelData.copyFilePages.go sid k page count) := by
    induction count generalizing k page with
    | zero => exact fun _ _ h => h
    | succ count ih =>
      rw [KernelData.copyFilePages.go]
      repeat' first | exact fun _ _ h => h | split
      intro space p h
      apply ih
      cases cop : k.copyFilePage sid page with
      | none => exact h
      | some u => exact cow_readable cop _ _ h
  unfold KernelData.copyFilePages
  split <;> first | exact fun _ _ h => h | apply go

/-- A completed copy preserves every previously readable page, including
pages whose backing identity changes under private-file copy-on-write. -/
theorem copyToUser_keeps_readable {k u : KernelData} {a bytes}
    (copy : k.copyToUser a bytes = some u) : KeepsReadable k u := by
  unfold KernelData.copyToUser at copy
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at copy
  obtain ⟨t,_,space,_,back,_,rfl⟩ := copy
  exact cowPages_readable k t.space a bytes.length

/-- Each byte of a successful user copy has a readable page in the post-state. -/
theorem copyToUser_readable {k u : KernelData} {a bytes}
    (copy : k.copyToUser a bytes = some u) :
    ∃ t, k.currentTask? = some t ∧ ∀ i < bytes.length,
      MappedRead u t.space ((a+i) / BackingStore.pageSize) := by
  obtain ⟨_,t,space,found,atSp,store⟩ := Attempt.copyToUser_frame copy
  have full : space.accessiblePrefix (k.copyFilePages t.space a bytes.length).backing .write a bytes.length =
      bytes.length := by
    apply Classical.byContradiction
    intro bad
    simp [AddressSpace.writeBytes,bad,guard] at store
    cases store
  refine ⟨t,found,fun i hi => ⟨space,atSp,readablePage_of_writable_prefix (a := a) (n := bytes.length) (b := (k.copyFilePages t.space a bytes.length).backing) (by omega) ?_⟩⟩
  rw [full]; omega

end ProvableZdr.Gate.Contracts.Wire
