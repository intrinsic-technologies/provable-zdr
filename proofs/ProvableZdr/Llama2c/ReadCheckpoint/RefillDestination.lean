import ProvableZdr.Llama2c.ReadCheckpoint.CallbackSpace
import ProvableZdr.Mallocng.Contracts
import ProvableZdr.Llama2c.Musl.Stdio.ReadFileCall
import LinuxUserProofs.Memory.Regions

namespace ProvableZdr.Llama2c.ReadCheckpoint
open X86 X86.Machine X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM
open LinuxUser.Syscalls LinuxUser.Syscalls.Files Musl.Stdio Img Mallocng LinuxUserProofs.Memory.Regions

private theorem noCopy {mp : AddressSpace.Mapping}
    (allowed : mp.pagePermissions.allows (LinuxUser.Machine.Platform.access .Memory_Write)=true) :
    mp.showsFile=false := by
  cases hb : mp.backing <;> cases hk : mp.kind <;> cases hs : mp.fileState <;>
    simp [AddressSpace.Mapping.pagePermissions,AddressSpace.Mapping.showsFile,hb,hk,hs,
      AddressSpace.Permissions.allows,LinuxUser.Machine.Platform.access] at allowed ⊢

/-- Every page intersecting a nonempty instruction-writable range already
allows an in-place store, so the regular read needs no private file copy. -/
theorem noFilePagesOfWrite {m : KernelData} {ptr n} (wr : Writable code m ptr n) (positive : 0<n) :
    NoFilePages (Memory.space m) ptr.toNat n := by
  intro page lo hi mp mapped
  let x := max ptr.toNat (page*4096)
  change ptr.toNat/4096 ≤ page at lo
  change page ≤ (ptr.toNat+n-1)/4096 at hi
  have at_ : x/4096=page := by dsimp [x]; omega
  have lower : ptr.toNat≤x := Nat.le_max_left ..
  have upper : x<ptr.toNat+n := by dsimp [x]; omega
  obtain ⟨mt,found,good⟩ := wr.2.1 (x-ptr.toNat) (by omega)
  have count : ptr.toNat+(x-ptr.toNat)=x := by omega
  change (Memory.space m).mapping? ((ptr.toNat+(x-ptr.toNat))/4096)=some mt at found
  rw [count,at_,mapped] at found
  cases found
  exact noCopy good

/-- Scalar requests have an empty first iovec. Its actual destination still
has one writable byte, the final byte of the requested header item. -/
theorem readDestination {m : KernelData} {sp ptr n} (sys : HeapSys m) (inj : AllInjective m)
    (current : m.currentSpace?=some sp) (wr : Writable code m ptr (max 1 n)) :
    ReadFileVector.Destination m sp ptr n := by
  have eq : Memory.space m=sp := by simp [Memory.space,current]
  have large : n≤max 1 n := Nat.le_max_right ..
  have sub : ptr.toNat+n≤ptr.toNat+max 1 n := Nat.add_le_add_left large _
  exact ⟨current,wr.sub (Nat.le_refl _) sub,eq ▸ (noFilePagesOfWrite wr (by omega)).sub (Nat.le_refl _) sub,
    fun a page off loc => sys.allocated.mapped a page off (eq ▸ loc),inj⟩

/-- The same absence-of-inode condition needed later by checkpoint mmap.
It rules out reading into an alias of the read's own file. -/
def UnmappedFile (sp : AddressSpace) (f : FileId) : Prop :=
  ∀ x mp pg, sp.mappingAt? x=some mp → mp.kind.filePage?=some pg → pg.file≠f

private theorem diffShared {sp : AddressSpace} {f} (absent : UnmappedFile sp f)
    {page : Nat} {mp : AddressSpace.Mapping} (member : (page,mp) ∈ sp.mappings.toList)
    {pg name} (kind : mp.kind=.sharedFile pg name) : pg.file≠f := by
  have found := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp member
  have hit : sp.mapping? page=some mp := (get?_mappings ..).symm.trans found
  apply absent (page*4096) mp pg _ (by rw [kind]; rfl)
  simpa [AddressSpace.mappingAt?,BackingStore.pageSize] using hit

theorem UnmappedFile.scalar {k : KernelData} {ctx : ReadTransferContext}
    (absent : UnmappedFile ctx.space ctx.file) (r : ReadRegularContext k ctx) : r.destinationFollowsSource=false := by
  unfold ReadRegularContext.destinationFollowsSource
  apply Bool.and_eq_false_iff.mpr
  right; apply List.any_eq_false.mpr
  rintro ⟨page,mp⟩ member
  cases kind : mp.kind <;> simp [kind]
  exact fun eq => ((diffShared absent member kind) eq).elim

theorem UnmappedFile.vector {k : KernelData} {ctx : ReadIovecTransferContext}
    (absent : UnmappedFile ctx.space ctx.file) (r : ReadIovecRegularContext k ctx) : r.destinationFollowsSource=false := by
  unfold ReadIovecRegularContext.destinationFollowsSource
  apply List.any_eq_false.mpr
  intro buf _
  apply Bool.eq_false_iff.mp
  apply List.any_eq_false.mpr
  rintro ⟨page,mp⟩ member
  cases kind : mp.kind <;> simp [kind]
  exact fun eq => ((diffShared absent member kind) eq).elim

end ProvableZdr.Llama2c.ReadCheckpoint
