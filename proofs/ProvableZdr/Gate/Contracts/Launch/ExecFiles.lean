import ProvableZdr.Gate.Contracts.Launch.ExecMetadata
import ProvableZdr.Gate.Contracts.Launch.Projection
import ProvableZdr.Gate.LinuxLemmas.Pipe

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUserPrelude

/-- Directory, file contents and storage limits established by the launch path.
Root ownership and mode follow from the immutable boot inode. -/
structure ExecFileLayout (s : KernelState) (tid : Tid) (body : List UInt8) : Prop where
  root : ∃ dir task fs,
    s.external.fileSystem.directories.get? 0 = some dir ∧ dir.complete = true ∧
    dir.entries.get? Llama2c.ckptName = some (.known 7) ∧ dir.entries.get? Llama2c.tokName = some (.known 5) ∧
    s.external.task? tid = some task ∧ s.external.fsContext? task.fsContext = some fs ∧ fs.currentDirectory = 0
  regular : ∀ (id : FileId) (bytes : List UInt8),
    (id = 7 ∧ bytes = Llama2c.ckptBytes body) ∨ (id = 5 ∧ bytes = Llama2c.tokBytes.toList) →
    ∃ md pages, s.external.fileSystem.metadata.get? id = some md ∧ md.kind = .regular ∧
      md.fileSystemType = some .tmpfs ∧ md.mode = 0o444 ∧ md.owner = 0 ∧ md.group = 0 ∧
      md.readOnlyMount = false ∧ md.maxBytes = .known (.exact Llama2c.maxLfsFileSize) ∧
      s.external.fileSystem.contents.get? id = some (.known bytes.length pages) ∧
      (∀ i < BackingStore.pageCount bytes.length, (pages.get? i).isSome = true) ∧
      FileContents.read (.known bytes.length pages) s.external.backing 0 bytes.length = some bytes

/-- Resolve the actual fd table after exec. Both output descriptors name
the same open file, and fd 0 names a different pipe. -/
theorem exec_stdio_files {e : Edge} {tid : Tid} (stdio : ExecStdio e) (hit : executed e tid = true) :
    ∃ input output source sink,
      descriptorFile? e.after tid 0 = some input ∧ descriptorFile? e.after tid 1 = some output ∧
      descriptorFile? e.after tid 2 = some output ∧ input.target = .pipe source ∧
      output.target = .pipe sink ∧ source ≠ sink := by
  obtain ⟨task,table,read,write,ht,ft,entries,inPipe,outPipe,fin,fout,hin,source,hout,sink,diff⟩ := stdio tid hit
  have entry (fd : DescriptorNumber) (id : OpenFileId)
      (member : (fd,⟨id,false⟩) ∈ ([(0,⟨read,false⟩),(1,⟨write,false⟩),(2,⟨write,false⟩)] :
          List (DescriptorNumber × DescriptorEntry))) :
      table.descriptors.get? fd = some ⟨id,false⟩ := by
    rw [← entries] at member
    exact Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp member
  have stdin := entry 0 read (.head _)
  have stdout := entry 1 write (.tail _ (.head _))
  have stderr := entry 2 write (.tail _ (.tail _ (.head _)))
  exact ⟨fin,fout,inPipe,outPipe,by simp only [descriptorFile?,ht,Option.bind_eq_bind,Option.bind_some,ft,stdin,hin],
    by simp only [descriptorFile?,ht,Option.bind_eq_bind,Option.bind_some,ft,stdout,hout],by simp only [descriptorFile?,ht,Option.bind_eq_bind,Option.bind_some,ft,stderr,hout],source,sink,diff⟩

/-- The selected child has a concrete projection as soon as the output pipe
has a reader that is an open description (`LinuxLemmas.Pipe.modeledPipeReader`;
`pipeHasReader` also counts read ends held outside the model, which the projection cannot use).
The resource lookups use the very same child task at exec. -/
theorem project_at_exec {e : Edge} {tid source sink loaded body}
    (current : e.after.external.current = some tid)
    (view : LaunchView e.after loaded tid) (files : ExecFileLayout e.after tid body)
    (stdio : ExecStdio e) (hit : executed e tid = true)
    (reader : LinuxLemmas.Pipe.modeledPipeReader e.after.external sink = true) :
    ∃ start, projectStart e.after tid source sink = some start := by
  unfold LinuxLemmas.Pipe.modeledPipeReader at reader
  obtain ⟨_, t, _, space, _, proc, _, task, _, _, process, _, _, vm, _⟩ := view
  obtain ⟨_, ft, fs, _, _, _, _, ht, context, _⟩ := files.root
  obtain ⟨dt,table,_,_,hd,fds,_⟩ := stdio tid hit
  have sameFs := Option.some.inj (ht.symm.trans task)
  have sameFds := Option.some.inj (hd.symm.trans task)
  subst ft dt
  obtain ⟨⟨id,f⟩, present, readable⟩ := List.any_eq_true.mp reader
  let sinkReader := fun x : OpenFileId × OpenFile => x.2.target == .pipe sink && decide x.2.Readable
  have matchesFile : sinkReader (id,f) = true := by
    have eqTest : (match f.target.testPipe with
      | .is p => p == sink && decide f.Readable
      | .isNot | .unknown => false) = sinkReader (id,f) := by
      dsimp only [sinkReader]
      cases f.target <;> rfl
    exact eqTest ▸ readable
  obtain ⟨held, found⟩ : ∃ held, e.after.external.openFiles.openFiles.toList.find? sinkReader = some held := by
    cases found : e.after.external.openFiles.openFiles.toList.find? sinkReader with
    | some x => exact ⟨x,rfl⟩
    | none => exact False.elim ((List.find?_eq_none.mp found _ present) matchesFile)
  rcases held with ⟨r,openFile⟩
  unfold projectStart
  simp only [current, beq_self_eq_true, Option.bind_some, Option.bind_eq_bind,
    task, process, vm, fds, context]
  change ∃ _, (e.after.external.openFiles.openFiles.toList.find? sinkReader).bind _ = some _
  rw [found]
  exact ⟨_,rfl⟩

/-- Linux's embedded descriptor table already holds every descriptor below
the child's limit of five, independently of previous parent allocations. -/
theorem exec_fd_capacity (table : FileTable) :
    min Llama2c.nofileLimit table.minCapacity = Llama2c.nofileLimit := by
  have initial : Llama2c.nofileLimit ≤ FileTable.initialCapacity := by decide
  have kept := Nat.le_trans initial (Nat.le_max_left _ table.highWaterMark)
  apply Nat.min_eq_left
  unfold FileTable.minCapacity
  split
  · exact Nat.le_trans kept (Nat.le_max_left ..)
  · exact kept

/-- Project the file layout and the inode-7 feature facts to the solo start. -/
theorem exec_projected_files_of_model {pre : List Edge} {exec : Edge} {tid : Tid} {source sink start body}
    (reach : Reached installed (pre ++ [exec]) exec.after)
    (files : ∀ e ∈ pre ++ [exec], OnlyModelFile e) (layout : ExecFileLayout exec.after tid body)
    (model : Files.modelFeatures exec.after.external)
    (projected : projectStart exec.after tid source sink = some start) : Llama2c.Files start tid body 7 5 := by
  apply project_exec_files projected
  obtain ⟨_,token,tk,ft⟩ := Files.boot_inode_features reach files
  constructor
  · obtain ⟨dir,task,fs,lookup,complete,ck,tok,taskAt,context,cwd⟩ := layout.root
    exact ⟨0,dir,_,task,fs,(files exec (by simp)).2.1.2.1,lookup,complete,ck,tok,Files.root_metadata_history reach files,
      rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,taskAt,context,cwd⟩
  · intro id bytes names
    obtain ⟨md,pages,found,kind,tmpfs,mode,uid,gid,mount,max,contents,bound,read⟩ := layout.regular id bytes names
    have good : Files.launchFeatures md ∧ md.mountPoint = false := by
      rcases names with ⟨rfl,_⟩ | ⟨rfl,_⟩
      · exact (model _ found).1
      · exact Option.some.inj (tk.symm.trans found) ▸ ft
    obtain ⟨⟨enc,ver,dax,acl⟩,point⟩ := good
    exact ⟨md,pages,found,kind,tmpfs,mode,uid,gid,mount,enc,ver,dax,acl,point,max,contents,bound,read⟩

end ProvableZdr.Gate.Proof
