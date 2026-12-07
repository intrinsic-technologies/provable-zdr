import ProvableZdr.Llama2c.ReadCheckpoint.Mmap.Placement
import ProvableZdr.Llama2c.Musl.Stdio.SeekKernel

namespace ProvableZdr.Llama2c.ReadCheckpoint.Mmap
open LinuxUser LinuxUserProofs LinuxUser.Syscalls LinuxUser.Syscalls.Files LinuxUser.Syscalls.Memory
open LinuxUserProofs.VM ProvableZdr.Spec.Llama2c

/-- The reopened read-only description at fd 3, in the kernel state seen by mmap. -/
structure Source (k : KernelData) where
  table : FileTable
  selected : k.currentFileTable? = some table
  file : FileContext k table
  fd : file.descriptor = 3
  status : file.openFile.status = 0x8000
  regular : file.metadata.kind = .regular
  tmpfs : file.metadata.fileSystemType = some .tmpfs
  pages : Std.TreeMap Nat BackingStore.PageId compare
  contents : k.fileSystem.contents.get? file.file = some (.known ckptLen pages)
  dense : ∀ i < BackingStore.pageCount ckptLen, (pages.get? i).isSome = true
  charge : Mmap.chargeGap? k file.file = none

abbrev fileArgs := arguments 3

/-- The checkpoint mapping's `mmap` source. -/
abbrev Source.mmapSource {k} (d : Source k) : LinuxUser.Syscalls.Memory.Mmap.Source :=
  .file d.file.file d.file.metadata d.file.openFile

/-- The form `executeFile` reads the checkpoint mapping's reply with. -/
abbrev Source.form {k} (d : Source k) (sp : AddressSpace) : Mmap.Form :=
  .ofFile fileArgs d.mmapSource.waits (d.mmapSource.preUnmapRefused sp k.capMmapFloor fileArgs)

/-- Mapping the checkpoint's regular tmpfs file has no interruptible wait, and a nonfixed mapping
is never settled before an unmapping: the form is that of a private file mapping without a wait. -/
theorem Source.form_eq {k} (d : Source k) (sp : AddressSpace) : d.form sp = .ofFile fileArgs false := by
  simp [Source.form, LinuxUser.Syscalls.Memory.Mmap.Source.waits,
    LinuxUser.Syscalls.Memory.Mmap.Source.preUnmapRefused, d.regular, d.tmpfs,
    (by decide : fileArgs.replaces = false)]
  rfl

/-- `form_eq` with the form spelled as `executeFile` builds it. -/
theorem Source.form_eq' {k} (d : Source k) (sp : AddressSpace) :
    Mmap.Form.ofFile fileArgs
        (LinuxUser.Syscalls.Memory.Mmap.Source.file d.file.file d.file.metadata d.file.openFile).waits
        ((LinuxUser.Syscalls.Memory.Mmap.Source.file d.file.file d.file.metadata d.file.openFile).preUnmapRefused
          sp k.capMmapFloor fileArgs) =
      .ofFile fileArgs false :=
  d.form_eq sp

/-- The checkpoint's tmpfs file is not on hugetlbfs. -/
theorem Source.notHugetlbfs {k} (d : Source k) : k.fileSystem.mayBeOnHugetlbfs d.file.file = false := by
  unfold FileSystem.mayBeOnHugetlbfs
  rw [d.file.metadataPresent]
  simp [d.tmpfs]

/-- The floor `cap_mmap_addr` holds a call to is at or below the one the kernel places at. -/
theorem capMmapFloor_le_placementFloor (s : KernelData) : s.capMmapFloor ≤ s.placementFloor := by
  have dac : s.dacMmapMinAddr.toOption.getD 0 ≤ s.mmapMinAddrAtLeast := by
    unfold KernelData.mmapMinAddrAtLeast KernelData.mmapMinAddr KernelData.dacMmapMinAddr
    split
    · rename_i launch _
      change launch.dacMmapMinAddr ≤ (launch.host.lsmMmapMinAddr.map
        (max launch.dacMmapMinAddr)).getD launch.dacMmapMinAddr
      cases launch.host.lsmMmapMinAddr with
      | none => exact Nat.le_refl _
      | some lsm => exact Nat.le_max_left _ _
    · exact Nat.zero_le _
  unfold KernelData.capMmapFloor KernelData.placementFloor
  split <;> omega

theorem sourceRun {k} (d : Source k) (ctx : Syscalls.Context) :
    (LinuxUser.Syscalls.Memory.Mmap.Source.resolve k d.table fileArgs).run ctx =
      .ok (.file d.file.file d.file.metadata d.file.openFile,ctx) := by
  have desc := descriptorContext_run k d.table d.file.descriptor d.file.entry d.file.openFile ctx
    d.file.descriptorPresent d.file.openFilePresent
  have fd : fileArgs.descriptor.toNat % 2^32 = d.file.descriptor := d.fd.symm
  have path : d.file.openFile.hasFlag OpenFlags.O_PATH = false := by
    unfold OpenFile.hasFlag; rw [d.status]; decide
  have picked : (descriptorContext? k d.table d.file.descriptor).run ctx =
      .ok (some d.file.toDescriptorContext,ctx) := desc
  have route : FileOperations.mmapRoute d.file.toDescriptorContext = .file d.file.file := by
    simp only [FileOperations.mmapRoute, d.file.targetIsFile]
  unfold LinuxUser.Syscalls.Memory.Mmap.Source.resolve
  rw [fd, StateT.run_bind, picked]
  simp only [bind, Except.bind, path, Bool.false_eq_true, ↓reduceIte, route,
    d.file.metadataPresent, d.regular, d.contents, StateT.run_pure]
  rfl

private theorem allowedAddress {sp m addr} (candidate : fileArgs.Candidate sp m addr) {capFloor : Nat}
    (floor : capFloor ≤ m) (keepsFixed : Bool) :
    Mmap.validatePlacement sp capFloor fileArgs addr keepsFixed = none := by
  obtain ⟨p,eq⟩ := placementOfCandidate candidate
  have unfolded := candidate
  have fixed : fileArgs.fixed = false := by decide
  have size : 0 < Syscalls.Memory.Range.byteLength fileArgs.length ∧
      Syscalls.Memory.Range.byteLength fileArgs.length ≤ fileArgs.addressLimit := by decide
  unfold Mmap.Arguments.Candidate at unfolded
  rw [fixed, ite_eq_right (by decide : ¬false = true), ite_eq_left size] at unfolded
  have range : addr + Syscalls.Memory.Range.byteLength lengthWord ≤ Syscalls.Memory.Range.taskSize :=
    unfolded.2.2.1
  have above : ¬addr < capFloor := Nat.not_lt.mpr (Nat.le_trans floor unfolded.1)
  have high : ¬addr + Syscalls.Memory.Range.byteLength fileArgs.length > Syscalls.Memory.Range.taskSize := Nat.not_lt.mpr range
  have alignment : addr % BackingStore.pageSize = 0 := eq ▸ p.aligned
  have fixedError : fileArgs.fixedAddressError? addr = none := by
    simp [Mmap.Arguments.fixedAddressError?, (by decide : fileArgs.fixed = false)]
  simp only [Mmap.validatePlacement, fixedError, Option.filter_none, (by decide : (fileArgs.length == 0) = false),
    (by decide : ¬Syscalls.Memory.Range.byteLength fileArgs.length > fileArgs.addressLimit),
    (by decide : fileArgs.hasFlag Mmap.Arguments.MAP_FIXED_NOREPLACE = false), high,
    alignment, above, Bool.false_and, Bool.false_eq_true, bne_self_eq_false, ↓reduceIte]

private theorem validateFile_none {sp : AddressSpace} {capFloor : Nat} {a : Mmap.Arguments} {addr}
    {md : FileMetadata} {of : OpenFile} (place : Mmap.validatePlacement sp capFloor a addr
      (md.fileSystemType.any (·.properties.keepsFixedAddress)) = none)
    (off : Range.fileMapOverflows (Mmap.maxMappedSize md) a.offset.toNat (Range.byteLength a.length) = false)
    (mt : (a.mappingType != Mmap.Arguments.MAP_PRIVATE) = false)
    (mv : (a.mappingType == Mmap.Arguments.MAP_SHARED_VALIDATE) = false)
    (sh : Mmap.sharesFile a = false)
    (access : (of.status.toNat % 4 != 0 && of.status.toNat % 4 != 2) = false)
    (reg : md.kind = FileKind.regular) : Mmap.validateFile sp capFloor a addr md of = none := by
  unfold Mmap.validateFile
  simp only [place, off, mt, mv, sh, access, reg, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  rfl

theorem validFile {k} (d : Source k) {sp m addr} (candidate : fileArgs.Candidate sp m addr)
    {capFloor : Nat} (floor : capFloor ≤ m) :
    Mmap.validateFile sp capFloor fileArgs addr d.file.metadata d.file.openFile = none :=
  validateFile_none (allowedAddress candidate floor _)
    (by unfold Mmap.maxMappedSize; rw [if_pos d.regular]; decide) (by decide) (by decide) (by decide)
    (by rw [d.status]; decide) d.regular

def chosenEffect {sp} {m : Nat} (k : KernelData) (id : AddressSpaceId) (file : FileId)
    (choice : Mmap.Choice sp m fileArgs (.ofFile fileArgs false)) : Effect :=
  match choice with
  | .failed errno _ => .returning errno.result k
  | .allocated a => Mmap.installFile k id fileArgs file a.val false ⟨0,Nat.zero_le _⟩
  | .failedAfterUnmap _ h _ => False.elim ((by decide : fileArgs.replaces ≠ true) h)

/-- Accepted checkpoint replies return an ordinary errno or a user-space mapping address. -/
theorem chosen_noRestart {k id file sp m} (choice : Mmap.Choice sp m fileArgs (.ofFile fileArgs false)) :
    Errno.restartCode? (chosenEffect k id file choice).value = none := by
  cases choice with
  | failed e allowed =>
    apply not_restart_of (P := fun e => (Mmap.Form.ofFile fileArgs false).mayFailWith fileArgs e = true) allowed
    intro c hc
    simp only [Errno.restartCodes, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl <;> decide
  | allocated a =>
    apply restartCode?_eq_none_of_lt
    change (BitVec.ofNat 64 a.val).toNat < _
    have low := (placementOfCandidate a.property).1.low
    unfold LinuxUserProofs.Memory.userLimit at low
    omega
  | failedAfterUnmap _ h => exact ((by decide : fileArgs.replaces ≠ true) h).elim

private theorem resolveFailed {α : Type} {k : KernelData} {id : AddressSpaceId} {sp : AddressSpace}
    {a : Mmap.Arguments} {check : Nat → Option Errno} {fails : Effect → α} {selects : Nat → α}
    {e : Errno} {m : Nat} {form : Mmap.Form} {allowed : form.mayFailWith a e = true} (rep : a.replaces = false) :
    Mmap.Choice.resolve (space := sp) (floor := m) (arguments := a) k id check fails selects (.failed e allowed) =
      fails (.returning e.result k) := by
  simp only [Mmap.Choice.resolve, rep, Bool.false_and, Bool.false_eq_true, ↓reduceIte]

private theorem resolveAllocated {α : Type} {k : KernelData} {id : AddressSpaceId} {sp : AddressSpace}
    {a : Mmap.Arguments} {check : Nat → Option Errno} {fails : Effect → α} {selects : Nat → α}
    {m : Nat} {form : Mmap.Form} (x : { address : Nat // a.Candidate sp m address }) (ok : check x.val = none) :
    Mmap.Choice.resolve (space := sp) (floor := m) (arguments := a) (form := form) k id check fails selects (.allocated x) =
      selects x.val := by
  simp only [Mmap.Choice.resolve, ok]

/-- The address selection of the checkpoint mapping, for a reply read with any form. -/
theorem resolution {k} (d : Source k) (id : AddressSpaceId) {sp} {form : Mmap.Form}
    (choice : Mmap.Choice sp k.placementFloor fileArgs form) :
    Mmap.Choice.resolve k id (Mmap.validateFile sp k.capMmapFloor fileArgs · d.file.metadata d.file.openFile)
        Except.error
        (fun address => Except.ok (d.file.file, address, Mmap.sharedMayWrite d.file.metadata d.file.openFile))
        choice =
      match choice with
      | .failed errno _ => .error (.returning errno.result k)
      | .allocated a => .ok (d.file.file,a.val,false)
      | .failedAfterUnmap _ h _ => False.elim ((by decide : fileArgs.replaces ≠ true) h) := by
  have ro : d.file.openFile.writable? = none := by
    have n : ¬OpenFile.Writable d.file.openFile := by
      intro ⟨_, perm⟩; rw [d.status] at perm
      exact (by decide : ¬((0x8000 : BitVec 64).toNat % 4 = 1 ∨ (0x8000 : BitVec 64).toNat % 4 = 2)) perm
    simp [OpenFile.writable?,n]
  have rep : fileArgs.replaces = false := by decide
  cases choice with
  | failed errno => exact resolveFailed rep
  | allocated a =>
    have ok : Mmap.validateFile sp k.capMmapFloor fileArgs a.val d.file.metadata d.file.openFile = none :=
      validFile d a.property (capMmapFloor_le_placementFloor k)
    have may : Mmap.sharedMayWrite d.file.metadata d.file.openFile = false := by
      simp only [Mmap.sharedMayWrite, ro, Option.isSome_none, Bool.false_and]
    have h := resolveAllocated (form := form) (k := k) (id := id) (fails := Except.error)
      (selects := fun address => Except.ok (d.file.file, address, Mmap.sharedMayWrite d.file.metadata d.file.openFile))
      (check := (Mmap.validateFile sp k.capMmapFloor fileArgs · d.file.metadata d.file.openFile)) a ok
    rw [h, may]
  | failedAfterUnmap _ h => exact ((by decide : fileArgs.replaces ≠ true) h).elim

theorem selection {k} (d : Source k) (id : AddressSpaceId) {sp}
    (choice : Mmap.Choice sp k.placementFloor fileArgs (d.form sp)) :
    Mmap.selectFile k id sp fileArgs d.mmapSource choice =
      match choice with
      | .failed errno _ => .error (.returning errno.result k)
      | .allocated a => .ok (d.file.file,a.val,false)
      | .failedAfterUnmap _ h _ => False.elim ((by decide : fileArgs.replaces ≠ true) h) := by
  have select : Mmap.selectFile k id sp fileArgs d.mmapSource choice =
      Mmap.Choice.resolve k id (Mmap.validateFile sp k.capMmapFloor fileArgs · d.file.metadata d.file.openFile)
        Except.error
        (fun address => Except.ok (d.file.file, address, Mmap.sharedMayWrite d.file.metadata d.file.openFile))
        choice := by
    cases choice <;> rfl
  rw [select, resolution d id choice]
  cases choice <;> rfl

end ProvableZdr.Llama2c.ReadCheckpoint.Mmap
