import ProvableZdr.Spec.Llama2c.Basic

/-! The release tmpfs, shared by the PID 1 and pipe launch specifications. -/
namespace ProvableZdr.Spec.Gate
open LinuxUser Llama2c

def engineElf : Prelude.Bytes.Chunked := include_chunked_bytes "../../../program/runq.elf"

def marker := "ZDR-EIF-MARKER\n".toUTF8.push 0

/-- initramfs_options=size=7G, confirmed by statfs in the pinned QEMU kernel. -/
def rootCapacityBytes : Nat := 7516192768

/-- Linux's default fs.nr_open, in file descriptors per process. -/
def linuxNrOpen : BitVec 64 := 1048576

structure RootImage where
  tree : FileSystem
  backing : BackingStore
  capacityBytes : Nat := rootCapacityBytes

def metadata (kind : FileKind) (mode : BitVec 32) : FileMetadata :=
  { tmpfsMeta kind mode with
    readOnlyMount := false
    noExecMount := false
    noDeviceMount := false
    fileCapabilities := .known false }

private def addFile (r : RootImage) (name : String) (id : FileId) (mode : BitVec 32)
    (len : Nat) (byte : Nat → UInt8) : RootImage :=
  let first := r.backing.nextPage
  let count := BackingStore.pageCount len
  let pages := (List.range count).foldl
    (fun ps i => ps.insert (first + i) (filePage byte i)) r.backing.pages
  let tree := r.tree
  { capacityBytes := r.capacityBytes
    tree := { tree with
      nextFile := max tree.nextFile (id+1)
      directories := tree.directories.modify 0 fun d =>
        {d with entries := d.entries.insert name.toUTF8.toList (.known id)}
      contents := tree.contents.insert id (.known len (pageMap first count))
      metadata := tree.metadata.insert id (metadata .regular mode) }
    backing := {r.backing with pages, nextPage := first + count} }

/-- Node IDs 0–6 are root, dev, nsm, init, engine, t and marker. The first fresh inode is /m. -/
def bootRoot (gate : Prelude.Bytes.Chunked) (minor : Nat) : RootImage :=
  let dev : Directory :=
    { parent := 0, complete := true,
      entries := ({} : Std.TreeMap _ _ compare).insert "nsm".toUTF8.toList (.known 2) }
  let root : Directory :=
    { parent := 0, complete := true,
      entries := ({} : Std.TreeMap _ _ compare).insert "dev".toUTF8.toList (.known 1) }
  let fs : FileSystem :=
    { nextFile := 3, contents := {}
      directories := (({} : Std.TreeMap _ _ compare).insert 0 root).insert 1 dev
      metadata := ((({} : Std.TreeMap _ _ compare).insert 0 {metadata .directory 0o755 with linkCount := 3}).insert
      1 (metadata .directory 0o755)).insert 2 (metadata (.device (.known .character ⟨10, minor⟩)) 0o600) }
  let r : RootImage := ⟨fs, {}, rootCapacityBytes⟩
  let r := addFile r "init" 3 0o555 gate.size gate.getD
  let r := addFile r "engine" 4 0o555 engineElf.size engineElf.getD
  let r := addFile r "t" 5 0o444 tokBytes.size tokBytes.getD
  addFile r ".zdr-eif" 6 0o444 marker.size (fun i => marker.data[i]?.getD 0)

def withWeights (root : RootImage) (body : List UInt8) : RootImage :=
  let bytes := ckptBytes body
  addFile root "m" root.tree.nextFile 0o444 bytes.length (fun i => bytes.getD i 0)

end ProvableZdr.Spec.Gate
