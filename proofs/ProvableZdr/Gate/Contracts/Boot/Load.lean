import ProvableZdr.Gate.Contracts.Boot.Image
import ProvableZdr.Gate.LinuxLemmas.LoadInit
import ProvableZdr.Llama2c.Deploy.Pages

namespace ProvableZdr.Gate.Qemu
open Spec Spec.Gate LinuxUser LinuxUserPrelude Loader

set_option maxRecDepth 8192

def input : Loader.Input := LinuxLemmas.initInput qemuBoot.arguments qemuBoot.environmentOptions

/-- What `sBoot` hands init for the QEMU boot. -/
def inherited : Loader.Inherited := LinuxLemmas.bootInherited gateElf qemuBoot

def configuration : Loader.Configuration := LinuxLemmas.bootConfiguration qemuBoot

def launch : Loader.Launch := LinuxLemmas.initLaunch configuration inherited

def state : KernelState := Loader.build P image input launch qemuBoot.choice pid1 none

theorem can_load : Loader.failure image input launch qemuBoot.choice none = none := by
  apply Option.isNone_iff_eq_none.mp
  decide +kernel

/-! ## The gate file's page tail (`mainTailFailure`)

lean-x86's loader compares the page cache past the end of the file `/init` names with
what the executable's mapping shows there. The boot root holds the gate's bytes on its first pages
(`gate_page`), zero past its end, as `image` shows them. The steps follow the proof for the
engine file (`Llama2c.Deploy.Admitted`): the loader's `TreeMap.filterMap` is rewritten away, since
its well-founded `link` does not reduce in the kernel. -/

private theorem search {m : FileMetadata} (c : Credentials) (acl : m.hasAcl = false)
    (mode : m.mode = 0o755) : checkSearchPermission m c = .permitted := by
  simp only [checkSearchPermission, checkPermission, acl, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  suffices permit : m.permissionBits c &&& AccessRequest.bits { execute := true } =
      AccessRequest.bits { execute := true } by
    simp [permittedByMode, permit]
  simp only [FileMetadata.permissionBits, mode]
  split <;> (first | rfl | split <;> rfl)

/-- `/init` names a regular file listed by a searchable tmpfs root. -/
private theorem resolve_init {fs : FileSystem} {dir : Directory} {rm m : FileMetadata} {f : FileId}
    (hr : fs.root? = some 0) (hd : fs.directories.get? 0 = some dir)
    (hm : fs.metadata.get? 0 = some rm) (kind : rm.kind = .directory)
    (type : rm.fileSystemType = some .tmpfs) (mode : rm.mode = 0o755)
    (encrypted : rm.encrypted = some false) (acl : rm.hasAcl = false)
    (fm : fs.metadata.get? f = some m) (regular : m.kind = .regular) (mount : m.mountPoint = false)
    (entry : dir.entries.get? "init".toUTF8.toList = some (.known f)) (start : FileId) (c : Credentials) :
    fs.resolveFrom start c LinuxLemmas.initPath .follow = .found f m := by
  have perm : checkSearchPermission rm c = .permitted := search c acl mode
  have good : LinuxLemmas.initPath.isEmpty = false ∧ LinuxLemmas.initPath.contains 0 = false ∧
      LinuxLemmas.initPath.length + 1 ≤ Syscalls.Files.pathMax ∧
      (Path.parse LinuxLemmas.initPath).absolute = true ∧
      (Path.parse LinuxLemmas.initPath).components = ["init".toUTF8.toList] ∧
      (Path.parse LinuxLemmas.initPath).trailingSlash = false := by decide +kernel
  have ordinary : "init".toUTF8.toList ≠ Path.dot ∧ "init".toUTF8.toList ≠ Path.dotDot ∧
      "init".toUTF8.toList.length ≤ nameMax := by decide +kernel
  simp only [FileSystem.resolveFrom, good.1, good.2.1, Nat.not_lt_of_ge good.2.2.1,
    good.2.2.2.1, good.2.2.2.2.1, good.2.2.2.2.2, Bool.false_eq_true, ↓reduceIte, hr]
  -- The resolver keeps its recursive walk and directory check private.
  run_tac Lean.Elab.Tactic.unfoldTarget (Lean.mkPrivateNameCore `LinuxUser.FileSystem.Resolve `LinuxUser.FileSystem.walk)
  run_tac Lean.Elab.Tactic.unfoldTarget (Lean.mkPrivateNameCore `LinuxUser.FileSystem.Resolve `LinuxUser.FileSystem.searchableDirectory)
  simp only [hd, hm, kind, type, FileSystemType.properties, encrypted, perm, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte, ordinary.1, ordinary.2.1, Nat.not_lt_of_ge ordinary.2.2,
    List.isEmpty_nil, Bool.false_and, Bool.and_false,
    FinalComponentPolicy.checksProtectedRegular, entry, fm, mount, regular]

private def putPages (old : Std.TreeMap Nat BackingStore.PageBytes) (first count : Nat)
    (byte : Nat → UInt8) :=
  (List.range count).foldl (fun ps i => ps.insert (first + i) (Spec.Llama2c.filePage byte i)) old

private theorem putPages_before (old : Std.TreeMap Nat BackingStore.PageBytes) (first count k : Nat)
    (byte : Nat → UInt8) (h : k < first) : (putPages old first count byte)[k]? = old[k]? := by
  unfold putPages
  rw [Llama2c.Deploy.insertPages]
  simp [Nat.not_le.mpr h]

private theorem putPages_at (old : Std.TreeMap Nat BackingStore.PageBytes) (first count i : Nat)
    (byte : Nat → UInt8) (h : i < count) :
    (putPages old first count byte)[first + i]? = some (Spec.Llama2c.filePage byte i) := by
  unfold putPages
  rw [Llama2c.Deploy.insertPages]
  simp [h]

/-- The boot root's backing pages: the gate's, the engine's, the tokenizer's, the marker's. -/
private theorem backing_pages (gate : Prelude.Bytes.Chunked) (minor : Nat) :
    (bootRoot gate minor).backing.pages =
      putPages (putPages (putPages (putPages {} 0 (BackingStore.pageCount gate.size) gate.getD)
          (0 + BackingStore.pageCount gate.size) (BackingStore.pageCount engineElf.size) engineElf.getD)
        (0 + BackingStore.pageCount gate.size + BackingStore.pageCount engineElf.size)
        Spec.Llama2c.tokPages Spec.Llama2c.tokBytes.getD)
      (0 + BackingStore.pageCount gate.size + BackingStore.pageCount engineElf.size +
        Spec.Llama2c.tokPages)
      (BackingStore.pageCount marker.size) (fun k => marker.data[k]?.getD 0) := rfl

/-- The gate's pages come first (`bootRoot`). -/
private theorem gate_page (gate : Prelude.Bytes.Chunked) (minor : Nat) {i : Nat}
    (hi : i < BackingStore.pageCount gate.size) :
    (bootRoot gate minor).backing.pages[0 + i]? = some (Spec.Llama2c.filePage gate.getD i) := by
  have engine : 0 + i < 0 + BackingStore.pageCount gate.size := by omega
  have tok : 0 + i < 0 + BackingStore.pageCount gate.size + BackingStore.pageCount engineElf.size := by
    omega
  have mark : 0 + i < 0 + BackingStore.pageCount gate.size + BackingStore.pageCount engineElf.size +
      Spec.Llama2c.tokPages := by omega
  rw [backing_pages, putPages_before _ _ _ _ _ mark, putPages_before _ _ _ _ _ tok,
    putPages_before _ _ _ _ _ engine, putPages_at _ _ _ _ _ hi]

/-- `/init` is inode 3, the gate's bytes on pages `0 ..< pageCount gate.size`. -/
private theorem init_contents (gate : Prelude.Bytes.Chunked) (minor : Nat) :
    (bootRoot gate minor).tree.contents.get? 3 =
      some (.known gate.size (Spec.Llama2c.pageMap 0 (BackingStore.pageCount gate.size))) := rfl

/-- The gate's last page, past `/init`'s end, read through the file's page map. -/
private theorem tail_read {o : Nat} (lo : 356352 ≤ o) (hi : o < 360448) :
    ({ pages := Std.TreeMap.filterMap (fun _ page => launch.inherited.backing.pages.get? page)
          (Spec.Llama2c.pageMap 0 (BackingStore.pageCount gateElf.size)),
        nextPage := BackingStore.pageCount gateElf.size } : BackingStore).read 0 o =
      gateElf.getD o := by
  have count : 87 < BackingStore.pageCount gateElf.size := by decide +kernel
  have page : BackingStore.pageOf 0 o = 87 := by
    show (0 * 4096 + o) / 4096 = (87 : Nat); omega
  have stored : (Std.TreeMap.filterMap (fun _ page => launch.inherited.backing.pages.get? page)
      (Spec.Llama2c.pageMap 0 (BackingStore.pageCount gateElf.size)))[87]? =
        some (Spec.Llama2c.filePage gateElf.getD 87) := by
    rw [Std.TreeMap.getElem?_filterMap', Llama2c.Deploy.pageMap_get, if_pos count, Option.bind_some,
      Std.TreeMap.get?_eq_getElem?]
    exact gate_page gateElf qemuBoot.minor count
  have idx : 87 * BackingStore.pageSize + (BackingStore.offsetOf 0 o).val = o := by
    show 87 * 4096 + (0 * 4096 + o) % 4096 = o; omega
  unfold BackingStore.read
  rw [page, stored]
  dsimp only
  rw [Llama2c.Deploy.filePage_byte, idx]

/-- Past its end, the gate file's last page and the gate image's mapping both show zeros. -/
private theorem tail_closed : (List.range (pageAlign gateElf.size - gateElf.size)).any
    (fun i => (if gateElf.size + i < pageAlign gateElf.size then
      gateElf.getD (gateElf.size + i) else 0) != image.mappedByte (gateElf.size + i)) = false := by
  decide +kernel

theorem tail_ok : Loader.mainTailFailure image input launch = none := by
  have resolved : launch.inherited.fileSystem.resolve launch.inherited.fsContext
      (launch.inherited.callerCredentials.getD launch.credentials) input.execfn .follow =
      .found 3 (Spec.Gate.metadata .regular 0o555) := by
    obtain ⟨dir, hd, entry⟩ : ∃ dir, launch.inherited.fileSystem.directories.get? 0 = some dir ∧
        dir.entries.get? "init".toUTF8.toList = some (.known 3) :=
      ⟨_, rfl, by rfl'⟩
    exact resolve_init rfl hd rfl rfl rfl rfl rfl rfl rfl rfl rfl entry _ _
  have contents : launch.inherited.fileSystem.contents.get? 3 =
      some (.known gateElf.size (Spec.Llama2c.pageMap 0 (BackingStore.pageCount gateElf.size))) :=
    init_contents gateElf qemuBoot.minor
  unfold mainTailFailure
  simp only [resolved, contents, Option.map_some]
  run_tac Lean.Elab.Tactic.unfoldTarget (Lean.mkPrivateNameCore `LinuxUser.Loader.Read `LinuxUser.Loader.regularFile)
  simp only [pure, Except.pure]
  run_tac Lean.Elab.Tactic.unfoldTarget (Lean.mkPrivateNameCore `LinuxUser.Loader.Read `LinuxUser.Loader.RegularFile.mappedByte)
  have size : gateElf.size = 359504 := by decide +kernel
  unfold failsIf
  rw [ite_eq_right_iff]
  intro failed
  simp only [Bool.and_eq_true, List.any_eq_true, List.mem_range] at failed
  obtain ⟨-, i, inside, differs⟩ := failed
  have bound : i < 944 := by
    rw [size, show pageAlign 359504 - 359504 = 944 by decide] at inside
    exact inside
  rw [tail_read (by omega) (by omega)] at differs
  have zeros := tail_closed
  rw [List.any_eq_false] at zeros
  exact absurd differs (zeros i (List.mem_range.mpr inside))

theorem loaded : sBoot Proof.installed gateElf qemuBoot = some state := by
  rw [LinuxLemmas.sBoot_eq read_image]
  have ok : Loader.loadInit P image qemuBoot.arguments qemuBoot.environmentOptions configuration
      inherited qemuBoot.choice = .ok state := by
    rw [LinuxLemmas.loadInit_eq_load (arguments := qemuBoot.arguments)
      (options := qemuBoot.environmentOptions) rfl (by decide)]
    exact LinuxUserProofs.VM.load_of_checks (by decide) (Option.isNone_iff_eq_none.mpr image_static)
      can_load tail_ok
  exact congrArg Except.toOption ok

theorem boot_ok : BootOk Proof.installed gateElf qemuBoot :=
  ⟨by rw [loaded]; rfl, by decide +kernel, rfl, image, read_image, possible⟩

end ProvableZdr.Gate.Qemu
