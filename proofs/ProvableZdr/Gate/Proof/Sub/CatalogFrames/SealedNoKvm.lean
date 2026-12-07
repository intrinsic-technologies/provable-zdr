import ProvableZdr.Gate.Proof.Sub.CatalogFrames.Kept
import ProvableZdr.Gate.LinuxLemmas.UserMemory

/-! # Files and KVM objects across a row that keeps the files

A row whose footprint keeps the files but not the pipes or the descriptions (`{ files := false }`)
must keep the tree and the file bytes, keep the pages sealed (`SealedFrame`), and, like every row
with a footprint, create no KVM object. `SN k u` is those two; it is a preorder, so `hwalk` proves
it for a handler. The leaves:

- an update outside the file system, the backing store, the spaces, the descriptions and the VMs
  (`SN.of_fields`), or one that changes the descriptions keeping `VM.NoKvm` (`SN.of_files`);
- a kernel store (`SN.of_stores`);
- a stack growth (`SN.growAt`);
- `setSignalMask`. -/

namespace ProvableZdr.Gate.Proof.Sub.CatalogFrames
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open ProvableZdr.Gate.Proof.Quiet ProvableZdr.Gate.Proof.Quiet.Handlers ProvableZdr.Gate.Proof.Quiet.Handlers.Walk
open ProvableZdr.Gate.Proof.KernelFrame

set_option maxRecDepth 8000

/-- The files are kept and the pages stay sealed; no KVM object appears. -/
def SN (k u : KernelData) : Prop := SealedFrame k u ∧ (VM.NoKvm k → VM.NoKvm u)

namespace SN

theorem refl (k : KernelData) : SN k k := ⟨.refl k, id⟩

theorem trans {a b c : KernelData} (ab : SN a b) (bc : SN b c) : SN a c :=
  ⟨ab.1.trans bc.1, fun free => bc.2 (ab.2 free)⟩

instance : Pre SN := ⟨refl, trans⟩

/-- An update that keeps the tree, the backing store and the spaces, and keeps `VM.NoKvm`. -/
theorem of_files {k u : KernelData} (fs : u.fileSystem = k.fileSystem)
    (back : u.backing = k.backing) (spaces : u.spaces = k.spaces)
    (nk : VM.NoKvm k → VM.NoKvm u) : SN k u :=
  ⟨fun sealed => ⟨⟨fs, fun _ _ _ _ => by rw [back]⟩, sealed.same fs (by rw [back]) spaces⟩, nk⟩

/-- An update outside the tree, the backing store, the spaces, the descriptions and the VMs. -/
theorem of_fields {k u : KernelData} (fs : u.fileSystem = k.fileSystem)
    (back : u.backing = k.backing) (spaces : u.spaces = k.spaces)
    (descs : u.openFiles.openFiles = k.openFiles.openFiles) (vms : u.drivers.kvm.vms = k.drivers.kvm.vms) :
    SN k u :=
  of_files fs back spaces fun free =>
    ⟨by simpa only [descs] using free.files, by rw [vms]; exact free.vms⟩

theorem of_fieldsOf {k u : KernelData} (h : fieldsOf u = fieldsOf k) : SN k u := by
  simp only [fieldsOf, Prod.mk.injEq] at h
  obtain ⟨_, b, c, d, _, f, g⟩ := h
  exact of_fields b c d (by rw [f]) (by rw [g])

/-- A kernel store. -/
theorem of_stores {k u : KernelData} (h : StoreEdits k u) : SN k u :=
  have o := Kept.Others.of_stores h
  ⟨sealed_stores h,
    fun free => ⟨by simpa only [o.openFiles] using free.files, by rw [o.kvm]; exact free.vms⟩⟩

theorem copyToUser {k u : KernelData} {addr bytes} (copied : k.copyToUser addr bytes = some u) :
    SN k u :=
  of_stores (StoreEdits.copy copied)

theorem copyFilePage_eq {k u : KernelData} {id n} (copied : k.copyFilePage id n = some u) :
    SN k u :=
  of_stores (StoreEdits.page copied)

theorem copyFilePage (k : KernelData) (id : AddressSpaceId) (n : Nat) :
    SN k ((k.copyFilePage id n).getD k) := by
  cases copied : k.copyFilePage id n with
  | none => exact refl k
  | some u => exact copyFilePage_eq copied

theorem copyFilePages (k : KernelData) (id : AddressSpaceId) (addr n : Nat) :
    SN k (k.copyFilePages id addr n) :=
  of_stores (StoreEdits.pages k id addr n)

theorem failedStore (k : KernelData) (addr n : Nat) : SN k (k.failedStore addr n) :=
  of_stores (StoreEdits.failedStore k addr n)

/-- A stack growth that extends the mapping `stack` found in the space. -/
theorem growAt (k : KernelData) (id : AddressSpaceId) (start count a : Nat)
    (stack : AddressSpace.Mapping) (hit : k.mappingAt? id a = some stack) :
    SN k (StackGrowth.grow k id start count stack.permissions stack.kind) :=
  ⟨sealed_grow k id start count _ _ (fun sealed => sealed.mapping_unshared hit),
    fun free => noKvm_grow free id start count _ _⟩

theorem setSignalMask (k : KernelData) (tid mask) : SN k (k.setSignalMask tid mask) :=
  of_fieldsOf (setSignalMask_fields k tid mask)

/-- A description release (`OpenRelease`). -/
theorem of_release {k u : KernelData} (h : OpenRelease k u) : SN k u :=
  of_files h.files h.backing h.spaces h.noKvm

theorem releaseOpenFilePure (k : KernelData) (file : OpenFileId) :
    SN k (k.releaseOpenFile file) :=
  of_release (OpenRelease.releaseOpenFilePure k file)
theorem releaseOpenFileChecked {k u : KernelData} {file es}
    (ok : k.releaseOpenFileCheckedE file = .ok (u, es)) : SN k u :=
  of_release (OpenRelease.releaseOpenFileChecked ok)
theorem releaseOpenFilesChecked {k u : KernelData} {files es}
    (ok : k.releaseOpenFilesChecked files = .ok (u, es)) : SN k u :=
  of_release (OpenRelease.releaseOpenFilesChecked ok)
theorem notifyPipeReaders (k : KernelData) (id : PipeId) (ev : BitVec 32) :
    SN k (k.notifyPipeReaders id ev) :=
  of_release (OpenRelease.notifyPipe k id ev).1
theorem notifyPipeWriters (k : KernelData) (id : PipeId) (ev : BitVec 32) :
    SN k (k.notifyPipeWriters id ev) :=
  of_release (OpenRelease.notifyPipe k id ev).2

end SN

/-! ## `VM.NoKvm` across description updates -/

/-- Setting the offset of a description the table holds. -/
theorem noKvm_setOffset {k : KernelData} (free : VM.NoKvm k) {id : OpenFileId} {file : OpenFile}
    (present : k.openFiles.openFiles.get? id = some file) (offset : Nat) :
    VM.NoKvm (k.setOpenFileOffset id file offset) :=
  VM.noKvm_setOpenFileOffset free id file offset (free.files id file present)

/-- Installing a description whose target is not a KVM object. -/
theorem noKvm_installOpenFile {k : KernelData} (free : VM.NoKvm k) (table : FileTableId)
    (fd : DescriptorNumber) (file : OpenFile) (flag : Bool)
    (target : ∀ o, file.target ≠ .driver (.kvm o)) :
    VM.NoKvm (k.installOpenFile table fd file flag) := by
  refine ⟨fun oid f hf o ho => ?_, free.vms⟩
  have get : (k.installOpenFile table fd file flag).openFiles.openFiles.get? oid =
      if oid = k.freshOpenFile then some file else k.openFiles.openFiles.get? oid := by
    simp only [KernelData.installOpenFile, KernelData.modifyFileTable, Std.TreeMap.get?_eq_getElem?,
      Std.TreeMap.getElem?_insert]
    by_cases same : oid = k.freshOpenFile
    · subst same
      simp [Std.ReflCmp.compare_self]
    · have ne : compare k.freshOpenFile oid ≠ .eq := fun eq => same (Nat.compare_eq_eq.mp eq).symm
      simp [ne, same]
  rw [get] at hf
  split at hf
  · cases hf; exact target o ho
  · exact free.files oid f hf o ho

/-! ## The walk -/

theorem sn_from_growing {k : KernelData} {α : Type} {body : SysM α} (hb : From SN k body) :
    From SN k (growingStacks body) :=
  from_growingAt (fun _ _ _ _ _ _ hit => SN.growAt _ _ _ _ _ _ hit) hb

macro_rules | `(tactic| hwalk_lemma) => `(tactic| with_reducible refine sn_from_growing ?_)

/-- A leaf `SN k u` where an equation `f m … = some (… u …)` produced `u`. -/
macro "sn_eq" t:term : tactic =>
  `(tactic| with_reducible refine SN.trans ?_ ($t (by with_reducible assumption)))

/-- `VM.NoKvm` across a description update. -/
macro "nokvm_close" : tactic => `(tactic| first
  | exact id
  | (intro free; exact ⟨free.files, free.vms⟩)
  | (intro free; exact VM.noKvm_mapEpolls free _)
  | (intro free; exact VM.noKvm_eraseOpenFile free _)
  | (intro free; exact noKvm_setOffset free (Files.DescriptorContext.openFilePresent _) _)
  | (intro free; exact noKvm_setOffset free (by assumption) _)
  | (intro free; refine noKvm_installOpenFile free _ _ _ _ ?_; intro _ h; cases h)
  | (intro free; refine noKvm_installOpenFile ?_ _ _ _ _ ?_ <;>
      first | exact ⟨free.files, free.vms⟩ | (intro _ h; cases h)))

/-- The relation's closers for `SN k u`. -/
macro "sn_base" : tactic => `(tactic| first
  | with_reducible exact SN.refl _
  | sn_eq SN.copyToUser
  | sn_eq SN.copyFilePage_eq
  | with_reducible exact SN.copyFilePage _ _ _
  | with_reducible exact SN.copyFilePages _ _ _ _
  | with_reducible exact SN.failedStore _ _ _
  | with_reducible exact SN.setSignalMask _ _ _
  | with_reducible exact SN.releaseOpenFilePure _ _
  | sn_eq SN.releaseOpenFileChecked
  | sn_eq SN.releaseOpenFilesChecked
  | with_reducible exact SN.notifyPipeReaders _ _ _
  | with_reducible exact SN.notifyPipeWriters _ _ _
  | (refine SN.of_fields ?_ ?_ ?_ ?_ ?_ <;> (ttys_eq; done))
  | (refine SN.of_files ?_ ?_ ?_ ?_ <;> first | (ttys_eq; done) | (nokvm_close; done)))

/-- Close `SN k u` by unfolding the update; results of `Option` and `Except` computations are
introduced with their equations. -/
macro "sn_leaf" : tactic => `(tactic| repeat' ((try dsimp only) <;> first
  | sn_base
  | (intros; injections; subst_vars; done)
  | (intros; injections; subst_vars; sn_base)
  | ((with_reducible show Walk.ExP _ _); intro _ _; (try dsimp only); sn_base)
  | ((with_reducible show Walk.OptP _ _); intro _ _; (try dsimp only); sn_base)
  | ((with_reducible show Walk.ExP _ _); rintro ⟨_, _⟩ _; (try dsimp only); sn_base)
  | ((with_reducible show Walk.OptP _ _); rintro ⟨_, _⟩ _; (try dsimp only); sn_base)
  | owalk
  | split
  | hunfold
  | ktrans
  | eq_route))

macro_rules | `(tactic| hwalk_leaf) => `(tactic| ((with_reducible show SN _ _); sn_leaf; done))

/-! ## Shared subroutines -/

set_option maxHeartbeats 1000000 in
theorem sn_writeUserScalar (n a v) : Walk.Act SN ((privconst% LinuxUser.Syscalls.UserMemory LinuxUser.Syscalls.writeUserScalar) n a v) :=
  Walk.Act.of_from fun _ => by repeat' hwalk
macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| with_reducible exact Walk.From.of_act (sn_writeUserScalar _ _ _))

set_option maxHeartbeats 1000000 in
theorem sn_writeUserBytesWithCount (a bs n full) :
    Walk.Act SN (writeUserBytesWithCount a bs n full) :=
  Walk.Act.of_from fun _ => by repeat' hwalk
macro_rules
  | `(tactic| hwalk_lemma) =>
    `(tactic| with_reducible exact Walk.From.of_act (sn_writeUserBytesWithCount _ _ _ _))

theorem sn_growing {α : Type} {body : SysM α} (h : Walk.Act SN body) :
    Walk.Act SN (growingStacks body) :=
  act_growingAt (fun _ _ _ _ _ _ hit => SN.growAt _ _ _ _ _ _ hit) h

end ProvableZdr.Gate.Proof.Sub.CatalogFrames
