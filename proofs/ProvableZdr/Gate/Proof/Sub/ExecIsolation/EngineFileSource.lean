import ProvableZdr.Gate.Proof.Sub.ExecIsolation.EngineBytes
import ProvableZdr.Gate.Proof.Sub.ExecIsolation.ExecFrame
import ProvableZdr.Gate.Proof.Sub.ExecIsolation.ExecImage
import ProvableZdr.Gate.Contracts.Launch.ExecTree
import LinuxUserProofs.VM.StackGrowth

/-!
# Inode 4 decodes to the deployed engine (fact (e'))

`program_of`: the executable the child's `execve` reads is `Llama2c.Deploy.program`.

* (a) `regular_reads`, `filePages_read`: the loader's private byte source for a regular file
  reads, width by width, as the file's bytes (`FileContents.byte`);
* (b) `decode_engine`: a file whose bytes are `Gate.engineElf`'s at every position decodes to
  `Llama2c.Deploy.program` (`read_of_bytes`, `Llama2c.Deploy.read_engine`);
* (c) `EngineFile`: inode 4 holds those bytes, at boot (`EngineFile.boot`, as ExecTree's
  `boot_tokenizer`) and after every edge that keeps the other inodes (`OnlyModelFile`), so at every
  reached state (`engine_file`);
* (d) `EngineFile.grows`: the stack-growth retries of the call keep it, since they keep the file
  system and every backing page below the allocation cursor, and the file's pages are below it
  (`PageAlloc.files`, part of `MachineInv`).
-/

namespace ProvableZdr.Gate.Proof.Sub.ExecIsolation
open Spec Spec.Gate Spec.Llama2c LinuxUser LinuxUserPrelude LinuxUserProofs

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option quotPrecheck false
/-- The loader's private byte source for a regular file (`Loader/Read.lean`). -/
local notation "RegularFile" => privconst% LinuxUser.Loader.Read LinuxUser.Loader.RegularFile
/-- Its constructor. -/
local notation "regularFile" => privconst% LinuxUser.Loader.Read LinuxUser.Loader.RegularFile.mk

/-! ## (a) The loader's byte source -/

/-- Width by width, the reader's byte source of a file reads as the file's bytes. -/
theorem regular_reads {size : Nat} {byte : Nat → UInt8} {d : Prelude.Bytes.Chunked}
    (same : ∀ o, byte o = d.getD o) :
    ∀ w o, Elf.ByteSource.readLE (regularFile size byte : RegularFile) o w = d.readLEBytewise o w
  | 0, _ => rfl
  | w + 1, o => by
    show (byte o).toNat + 256 * Elf.ByteSource.readLE (regularFile size byte : RegularFile) (o + 1) w =
      (d.getD o).toNat + 256 * d.readLEBytewise (o + 1) w
    rw [same o, regular_reads same w (o + 1)]

/-- The page store `readExecutableFile` builds over a file's page map reads as the file. -/
theorem filePages_read (pages : Std.TreeMap Nat BackingStore.PageId compare) (backing : BackingStore)
    (n o : Nat) :
    ({ nextPage := n, pages := pages.filterMap fun _ page => backing.pages.get? page } :
      BackingStore).read 0 o = FileContents.byte pages backing o := by
  have lt := Nat.mod_lt o (show 0 < BackingStore.pageSize by decide)
  have page0 : BackingStore.pageOf 0 o = o / BackingStore.pageSize := by
    simp [BackingStore.pageOf]
  have off0 : BackingStore.offsetOf 0 o = ⟨o % BackingStore.pageSize, lt⟩ := by
    simp [BackingStore.offsetOf]
  unfold FileContents.byte
  rw [Std.TreeMap.get?_eq_getElem?]
  cases h : pages[o / BackingStore.pageSize]? with
  | none =>
    simp only [BackingStore.read, page0, Std.TreeMap.getElem?_filterMap', h, Option.bind_none]
  | some p =>
    show _ = backing.read p (o % BackingStore.pageSize)
    cases q : backing.pages[p]? with
    | none =>
      simp only [BackingStore.read, page0, Std.TreeMap.getElem?_filterMap', h, Option.bind_some,
        Std.TreeMap.get?_eq_getElem?, q, VM.pageOf_of_lt p _ lt]
    | some bytes =>
      rw [Llama2c.Deploy.backing_read backing q _ lt]
      simp only [BackingStore.read, page0, off0, Std.TreeMap.getElem?_filterMap', h,
        Option.bind_some, Std.TreeMap.get?_eq_getElem?, q]

/-! ## (b) Decoding -/

/-- The reader's size is the file's. -/
private theorem size_of_read {α : Type} [Elf.ByteSource α] {file : α} {program : Loader.Executable}
    (h : readExecutable file = .ok program) : program.size = Elf.ByteSource.size file := by
  unfold readExecutable at h
  cases hs : Elf.segments file with
  | error e => simp [hs, bind, Except.bind] at h
  | ok view =>
    simp only [hs, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
    subst h
    rfl

/-- Past the end of the file, the reader's bytes are zero. -/
private theorem byte_past {α : Type} [Elf.ByteSource α] {file : α} {program : Loader.Executable}
    (h : readExecutable file = .ok program) (o : Nat) (past : Elf.ByteSource.size file ≤ o) :
    program.byte o = 0 := by
  unfold readExecutable at h
  cases hs : Elf.segments file with
  | error e => simp [hs, bind, Except.bind] at h
  | ok view =>
    simp only [hs, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
    subst h
    simp [Elf.byte?, Elf.read?, Elf.inFile, show ¬ o + 1 ≤ Elf.ByteSource.size file by omega]

/-- Setting an executable's mapped bytes to what they already are leaves it unchanged. -/
private theorem with_mappedByte (p : Loader.Executable) (f : Nat → UInt8) (same : ∀ o, f o = p.mappedByte o) :
    { p with mappedByte := f } = p := by
  have eq : f = p.mappedByte := funext same
  subst eq
  rfl

/-- A file whose bytes are the engine's at every position decodes to the deployed program. -/
theorem decode_engine {pages : Std.TreeMap Nat BackingStore.PageId compare} {backing : BackingStore}
    (bytes : ∀ o, FileContents.byte pages backing o = engineElf.getD o) :
    Loader.readExecutableFile (.known engineElf.size pages) backing = .ok Llama2c.Deploy.program := by
  have source : BackingStore.read
      { nextPage := BackingStore.pageCount engineElf.size
        pages := pages.filterMap fun _ page => backing.pages.get? page } 0 = engineElf.getD :=
    funext fun o => (filePages_read pages backing _ o).trans (bytes o)
  have decoded : Loader.readExecutable (regularFile engineElf.size engineElf.getD : RegularFile) =
      .ok Llama2c.Deploy.program :=
    (read_of_bytes _ engine_sealed rfl fun o w => regular_reads (fun _ => rfl) w o).trans
      Llama2c.Deploy.read_engine
  -- The pin's reader sets `mappedByte` to the file's bytes up to its last page; for the engine
  -- those are the program's own bytes (zero past the file on both sides).
  have mapped : ∀ o, (if o < Loader.pageAlign engineElf.size then engineElf.getD o else 0) =
      Llama2c.Deploy.program.mappedByte o := by
    intro o
    rw [VM.mappedByte_of_readExecutable decoded]
    by_cases inside : o < engineElf.size
    · rw [if_pos (Nat.lt_of_lt_of_le inside (by decide +kernel)),
        VM.byte_of_readExecutable decoded o (by rw [size_of_read decoded]; exact inside)]
      show _ = UInt8.ofNat ((engineElf.getD o).toNat + 256 * 0)
      simp
    · have past : engineElf.getD o = 0 := by
        simp [Prelude.Bytes.Chunked.getD, Prelude.Bytes.Chunked.get?, inside]
      rw [past, ite_self]
      exact (byte_past decoded o (Nat.not_lt.mp inside)).symm
  unfold Loader.readExecutableFile
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Loader.Read `LinuxUser.Loader.regularFile))))
  simp only [source, bind, Except.bind, pure, Except.pure]
  try dsimp +zetaHave only
  split
  · rename_i script
    exact absurd script (by decide +kernel)
  · rw [decoded]
    revert mapped
    generalize Llama2c.Deploy.program = p
    intro mapped
    exact congrArg Except.ok (with_mappedByte p _ mapped)

/-! ## (c) Inode 4 at every reached state -/

/-- Inode 4's bytes are the engine's, at every position. -/
def EngineFile (k : KernelData) : Prop :=
  ∃ pages, k.fileSystem.contents.get? 4 = some (.known engineElf.size pages) ∧
    ∀ o, FileContents.byte pages k.backing o = engineElf.getD o

private abbrev engineFirst := 0 + BackingStore.pageCount gateElf.size
local notation "PutBefore" => privconst% ProvableZdr.Llama2c.Deploy.Root ProvableZdr.Llama2c.Deploy.Admitted.putPages_before
local notation "PutAt" => privconst% ProvableZdr.Llama2c.Deploy.Root ProvableZdr.Llama2c.Deploy.Admitted.putPages_at
local notation "Put" => privconst% ProvableZdr.Llama2c.Deploy.Root ProvableZdr.Llama2c.Deploy.Admitted.putPages
local notation "BootRead" => privconst% ProvableZdr.Gate.Contracts.Launch.ExecTree ProvableZdr.Gate.Proof.Files.boot_read

private theorem boot_engine_page (minor : Nat) {i : Nat} (lt : i < BackingStore.pageCount engineElf.size) :
    (bootRoot gateElf minor).backing.pages[engineFirst + i]? = some (filePage engineElf.getD i) := by
  change (Put (Put (Put _ engineFirst (BackingStore.pageCount engineElf.size) engineElf.getD)
    (engineFirst + BackingStore.pageCount engineElf.size) tokPages tokBytes.getD)
    (engineFirst + BackingStore.pageCount engineElf.size + tokPages) _ _)[engineFirst + i]? = _
  rw [PutBefore _ _ _ _ _ (by omega), PutBefore _ _ _ _ _ (by omega), PutAt _ _ _ _ _ lt]

theorem EngineFile.boot {b s} (loaded : sBoot installed gateElf b = some s) : EngineFile s.external := by
  refine ⟨pageMap engineFirst (BackingStore.pageCount engineElf.size), ?_, fun o => ?_⟩
  · rw [(Files.boot_files loaded).1]
    rfl
  · have off := Nat.mod_lt o (show 0 < BackingStore.pageSize by decide)
    unfold FileContents.byte
    rw [Std.TreeMap.get?_eq_getElem?, Llama2c.Deploy.pageMap_get]
    by_cases inside : o / BackingStore.pageSize < BackingStore.pageCount engineElf.size
    · rw [if_pos inside]
      show s.external.backing.read (engineFirst + o / BackingStore.pageSize) (o % BackingStore.pageSize) = _
      have held : engineFirst + o / BackingStore.pageSize <
          (bootRoot gateElf b.minor).backing.nextPage := by
        change _ < engineFirst + BackingStore.pageCount engineElf.size + tokPages +
          BackingStore.pageCount marker.size
        omega
      rw [BootRead loaded held off, Llama2c.Deploy.backing_read _ (boot_engine_page b.minor inside) _ off,
        Llama2c.Deploy.filePage_byte, Nat.div_add_mod']
    · rw [if_neg inside]
      show (0 : UInt8) = _
      have past : engineElf.size ≤ o := by
        unfold BackingStore.pageCount BackingStore.pageSize at inside
        omega
      exact (show engineElf.getD o = 0 by
        simp [Prelude.Bytes.Chunked.getD, Prelude.Bytes.Chunked.get?, Nat.not_lt.mpr past]).symm

/-- An edge that keeps every inode but the model's keeps inode 4's bytes. -/
theorem EngineFile.after {e : Edge} (files : OnlyModelFile e) (old : EngineFile e.before.external) :
    EngineFile e.after.external := by
  obtain ⟨ps, atFile, bytes⟩ := old
  obtain ⟨_, _, _, _, _, _, contents, _, _, pages⟩ := files
  refine ⟨ps, (contents 4 (by decide)).symm.trans atFile, fun o => ?_⟩
  rw [← bytes o]
  unfold FileContents.byte
  cases page : ps.get? (o / BackingStore.pageSize) with
  | none => rfl
  | some p =>
    have mem : p ∈ (FileContents.known engineElf.size ps).pages :=
      List.mem_map.mpr ⟨(_, p), Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr page, rfl⟩
    exact (pages 4 _ (by decide) atFile p mem _ (Nat.mod_lt _ (by decide))).symm

/-- Inode 4 holds the engine at every state reached through edges that keep the other inodes. -/
theorem engine_file {h s} (reach : Reached installed h s) (files : ∀ e ∈ h, OnlyModelFile e) :
    EngineFile s.external := by
  induction reach with
  | boot _ loaded => exact EngineFile.boot loaded
  | @snoc hist before d after es prior step ih =>
    exact EngineFile.after (e := ⟨before, d, after, es⟩) (files _ (by simp))
      (ih fun e mem => files e (List.mem_append_left _ mem))

/-! ## (d) Across the call's stack growth -/

/-- Stack growth keeps the file system and every byte of the pages allocated before it. -/
theorem grows_keeps {k v : KernelData} (growth : KernelFrame.Grows k v) :
    v.fileSystem = k.fileSystem ∧ k.backing.nextPage ≤ v.backing.nextPage ∧
      ∀ p off, p < k.backing.nextPage → off < BackingStore.pageSize →
        v.backing.read p off = k.backing.read p off := by
  induction growth with
  | refl => exact ⟨rfl, Nat.le_refl _, fun _ _ _ _ => rfl⟩
  | grow _ id start count region _ ih =>
    obtain ⟨fs, next, reads⟩ := ih
    refine ⟨?_, ?_, fun p off low offLt => ?_⟩
    · rw [← fs]
      unfold StackGrowth.grow
      split <;> rfl
    · rw [VM.stackGrowth_nextPage]
      exact Nat.le_trans next (Nat.le_add_right _ _)
    · rw [VM.stackGrowth_read_below _ _ _ _ _ _ _ _ (Nat.lt_of_lt_of_le low next) offLt]
      exact reads p off low offLt

theorem EngineFile.grows {k v : KernelData} (alloc : ∀ p ∈ k.fileSystem.pages, p < k.backing.nextPage)
    (growth : KernelFrame.Grows k v) (old : EngineFile k) : EngineFile v := by
  obtain ⟨fs, _, reads⟩ := grows_keeps growth
  obtain ⟨ps, atFile, bytes⟩ := old
  refine ⟨ps, by rw [fs]; exact atFile, fun o => ?_⟩
  rw [← bytes o]
  unfold FileContents.byte
  cases page : ps.get? (o / BackingStore.pageSize) with
  | none => rfl
  | some p =>
    have mem : p ∈ k.fileSystem.pages := by
      unfold FileSystem.pages
      exact List.mem_flatMap.mpr ⟨(4, .known engineElf.size ps),
        Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr atFile,
        List.mem_map.mpr ⟨(_, p), Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr page, rfl⟩⟩
    exact reads p _ (alloc p mem) (Nat.mod_lt _ (by decide))

/-! ## The executable -/

/-- Fact (e'): the child's `execve` of `/engine` reads the deployed program. -/
theorem program_of {h s w} (inv : Invariant installed h s w) (mi : MachineInv s)
    (files : ∀ e ∈ h, OnlyModelFile e) {v : ExecRead} {raw tid ip sp u}
    (growth : KernelFrame.Grows s.external v.kernel) (holds : v.Holds raw tid ip sp u)
    (path : v.path = enginePath) : v.executable = Llama2c.Deploy.program := by
  obtain ⟨fs, _, _⟩ := grows_keeps growth
  have opened := holds.opened
  rw [path] at opened
  have inode : v.file.file = 4 := open_engine inv (holds.openingFiles.trans fs) opened
  obtain ⟨ps, atFile, bytes⟩ := (engine_file inv.reached files).grows mi.peerPages.2.files growth
  have contents := holds.contents
  rw [inode, atFile] at contents
  have exe := holds.executable
  rw [← Option.some.inj contents, decode_engine bytes] at exe
  exact (Except.ok.inj exe).symm

end ProvableZdr.Gate.Proof.Sub.ExecIsolation
