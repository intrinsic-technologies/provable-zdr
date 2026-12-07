import ProvableZdr.Gate.Contracts.Launch.ExecFiles
import ProvableZdr.Llama2c.Deploy.Root
import ProvableZdr.Gate.LinuxLemmas.LoadInit

namespace ProvableZdr.Gate.Proof.Files
open Spec Spec.Gate Spec.Llama2c LinuxUser LinuxUser.Loader Llama2c.Deploy

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option quotPrecheck false

/-- The immutable directory facts hold for every selected prefix, including a
failed create that installed inode 7. -/
theorem exec_directory {h s} (reach : Reached installed h s)
    (files : ∀ e ∈ h, OnlyModelFile e) :
    ∀ dir, s.external.fileSystem.directories.get? 0 = some dir →
      dir.complete = true ∧ dir.entries.get? tokName = some (.known 5) := by
  induction reach with
  | boot boot loaded =>
    intro dir atRoot
    rw [(boot_files loaded).1] at atRoot
    have eq := Option.some.inj atRoot
    subst dir
    exact ⟨rfl,by rfl'⟩
  | @snoc hist before d after es prior step ih =>
    intro dir found
    obtain ⟨_,_,_,_,_,_,_,_,names,_⟩ := files ⟨before,d,after,es⟩ (by simp)
    obtain ⟨old,was,_,complete,entries,_⟩ := names _ found
    obtain ⟨closed,tok⟩ := ih (fun e mem => files e (List.mem_append_left _ mem)) _ was
    exact ⟨complete.symm.trans closed,(entries tokName (by decide +kernel)).symm.trans tok⟩

private theorem init_read {exe argv envp cfg boot choice s}
    (loaded : (Loader.loadInit P exe argv envp cfg boot choice).toOption = some s)
    (static : exe.interpreterHeader = none)
    {p off : Nat} (held : p < boot.backing.nextPage) (bound : off < BackingStore.pageSize) :
    s.external.backing.read p off = boot.backing.read p off := by
  obtain rfl := LinuxLemmas.loadInit_build_static static loaded
  exact built_read _ _ _ _ _ held bound

private theorem boot_read {b s} (loaded : sBoot installed gateElf b = some s)
    {p off : Nat} (held : p < (bootRoot gateElf b.minor).backing.nextPage) (bound : off < BackingStore.pageSize) :
    s.external.backing.read p off = (bootRoot gateElf b.minor).backing.read p off := by
  unfold sBoot at loaded
  cases exe : readExecutable gateElf with
  | error reason => simp [exe,Except.toOption] at loaded
  | ok image =>
    simp only [exe,Except.toOption] at loaded
    exact init_read (exe := image) (argv := b.arguments) (envp := b.environmentOptions) (cfg := _) (boot := _) (choice := b.choice) loaded (LinuxLemmas.gate_static exe) held bound

private abbrev first (gate : Prelude.Bytes.Chunked) := 0 + BackingStore.pageCount gate.size + BackingStore.pageCount engineElf.size
local notation "PutBefore" => privconst% ProvableZdr.Llama2c.Deploy.Root ProvableZdr.Llama2c.Deploy.Admitted.putPages_before
local notation "PutAt" => privconst% ProvableZdr.Llama2c.Deploy.Root ProvableZdr.Llama2c.Deploy.Admitted.putPages_at
local notation "Put" => privconst% ProvableZdr.Llama2c.Deploy.Root ProvableZdr.Llama2c.Deploy.Admitted.putPages

private theorem boot_token_page (minor : Nat) {gate : Prelude.Bytes.Chunked} {i} (lt : i < tokPages) :
    (bootRoot gate minor).backing.pages[first gate + i]? = some (filePage tokBytes.getD i) := by
  change (Put (Put _ (first gate) tokPages tokBytes.getD) (first gate + tokPages) _ _)[first gate + i]? = _
  rw [PutBefore _ _ _ _ _ (Nat.add_lt_add_left lt _), PutAt _ _ _ _ _ lt]

/-- Dense page map and full authenticated readback used for the two files at exec. -/
def FileData (s : KernelState) (id : FileId) (bytes : List UInt8) : Prop :=
  ∃ pages, s.external.fileSystem.contents.get? id = some (.known bytes.length pages) ∧
    (∀ i < BackingStore.pageCount bytes.length, (pages.get? i).isSome = true) ∧
    FileContents.read (.known bytes.length pages) s.external.backing 0 bytes.length = some bytes

private theorem boot_tokenizer {b s} (loaded : sBoot installed gateElf b = some s) :
    FileData s 5 tokBytes.toList := by
  have len := chunkLength tokBytes
  refine ⟨pageMap (first gateElf) tokPages,?_,?_,?_⟩
  · rw [(boot_files loaded).1,len]; rfl
  · intro i lt
    rw [len] at lt
    simp [Std.TreeMap.get?_eq_getElem?,pageMap_get,tokPages,lt]
  · rw [show tokPages = BackingStore.pageCount tokBytes.toList.length from congrArg _ len.symm]
    apply dense_read
    intro i lt
    rw [len] at lt
    have pg : i / BackingStore.pageSize < tokPages := page_inside lt
    have off := Nat.mod_lt i (by decide : 0 < BackingStore.pageSize)
    have held : first gateElf + i / BackingStore.pageSize < (bootRoot gateElf b.minor).backing.nextPage := by
      change _ < first gateElf + tokPages + BackingStore.pageCount marker.size
      omega
    rw [boot_read loaded held off,backing_read _ (boot_token_page b.minor pg) _ off,filePage_byte,Nat.div_add_mod']
    exact (chunkAt tokBytes lt).symm

private theorem data_after {e : Edge} {id bytes} (files : OnlyModelFile e) (other : id ≠ 7)
    (before : FileData e.before id bytes) : FileData e.after id bytes := by
  obtain ⟨ps,atFile,dense,bytesAt⟩ := before
  obtain ⟨_,_,_,_,_,_,contents,_,_,pages⟩ := files
  refine ⟨ps,(contents id other).symm.trans atFile,dense,?_⟩
  suffices same : ∀ i, FileContents.byte ps e.after.external.backing i = FileContents.byte ps e.before.external.backing i by
    simpa only [FileContents.read,same] using bytesAt
  intro i
  unfold FileContents.byte
  cases page : ps.get? (i / BackingStore.pageSize) with
  | none => rfl
  | some p =>
    have mem : p ∈ (FileContents.known bytes.length ps).pages :=
      List.mem_map.mpr ⟨(_,p),Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr page,rfl⟩
    exact (pages id _ other atFile p mem _ (Nat.mod_lt _ (by decide))).symm

theorem exec_tokenizer {h s} (reach : Reached installed h s) (files : ∀ e ∈ h, OnlyModelFile e) :
    s.external.fileSystem.metadata.get? 5 = some (metadata .regular 0o444) ∧ FileData s 5 tokBytes.toList := by
  induction reach with
  | boot _ loaded => exact ⟨by rw [(boot_files loaded).1]; rfl, boot_tokenizer loaded⟩
  | @snoc hist before d after es prior step ih =>
    have last := files ⟨before,d,after,es⟩ (by simp)
    obtain ⟨md,bytes⟩ := ih fun e mem => files e (List.mem_append_left _ mem)
    exact ⟨(last.2.2.2.2.2.1 5 (by decide)).symm.trans md, data_after last (by decide) bytes⟩

/-- The writable checkpoint and the child's working directory are the
request-specific inputs. Boot and the per-edge file frame supply the tokenizer
pages, its metadata, and both directory-name lookups at the selected exec. -/
theorem exec_file_layout {pre : List Edge} {e : Edge} {tid : Tid} {body : List UInt8}
    (reach : Reached installed (pre ++ [e]) e.after) (files : ∀ x ∈ pre ++ [e], OnlyModelFile x)
    (cwd : ∃ t fs, e.after.external.task? tid = some t ∧
      e.after.external.fsContext? t.fsContext = some fs ∧ fs.currentDirectory = 0)
    (created : ∃ md, e.after.external.fileSystem.metadata.get? 7 = some md ∧
      md.fileSystemType = some .tmpfs ∧ md.readOnlyMount = false ∧ md.maxBytes = .known (.exact maxLfsFileSize))
    (model : FileData e.after 7 (ckptBytes body)) : ExecFileLayout e.after tid body := by
  obtain ⟨m,atModel,tmpfs,mount,large⟩ := created
  obtain ⟨kind,mode,owner,group,dir,root,link⟩ := (files e (by simp)).2.2.2.1 m atModel
  obtain ⟨complete,tok⟩ := exec_directory reach files dir root
  obtain ⟨task,fs,selected,context,current⟩ := cwd
  refine ⟨⟨dir,task,fs,root,complete,link,tok,selected,context,current⟩,?_⟩
  rintro id bytes (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
  · obtain ⟨pages,found,dense,read⟩ := model
    exact ⟨m,pages,atModel,kind,tmpfs,mode,owner,group,mount,large,found,dense,read⟩
  · obtain ⟨md,pages,found,dense,read⟩ := exec_tokenizer reach files
    exact ⟨_,pages,md,rfl,rfl,rfl,rfl,rfl,rfl,rfl,found,dense,read⟩

end ProvableZdr.Gate.Proof.Files
