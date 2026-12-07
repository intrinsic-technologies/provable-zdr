import ProvableZdr.Gate.Proof.Sub.Pid1Entries.ModelFileHistory
import ProvableZdr.Gate.Proof.Machine.Extra.CopyGrowth

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs Syscalls
open Pid1Entries Pid1Entries.ModelFile

private def RecordedModel (fs : FileSystem) := ∀ reason, fs.contents.get? 7 ≠ some (.unknown reason)

private theorem recordedCreate {h s w u es answers c} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (step : Engine.step P s (.reply answers) = .next u es) (observed : (Edge.mk s (.reply answers) u es).call = some c)
    (pid : c.tid = pid1) (nr : c.nr = 2) (flags : c.args.arg2 = 0x800c1) (old : RecordedModel s.external.fileSystem) :
    RecordedModel u.external.fileSystem := by
  obtain ⟨tid, n, a, res⟩ := c
  dsimp only at pid nr flags
  subst pid
  obtain ⟨_, call, _, cnr, cargs⟩ := pending_of_reply observed
  dsimp only at cnr cargs
  have number : Engine.syscallNumber call.entry.context = 2 :=
    BitVec.eq_of_toNat_eq (by rw [← cnr, nr]; rfl)
  obtain ⟨create, _⟩ := modelOpenArgs inv src call number
  obtain ⟨ptr, mode⟩ := create (cargs ▸ flags)
  rw [← cargs] at ptr mode
  have layout := inv.endpoint.refined.machine.images
  obtain ⟨_, _, _, _, _, vm, _⟩ := layout.source
  obtain ⟨t, task, _⟩ := inv.endpoint.pid1Process.task
  have current : s.external.current = some pid1 := Files.actor_of_call observed
  have active : s.external.currentTask? = some t := by
    simp [KernelData.currentTask?, current, task]
  obtain ⟨r, dispatch, complete⟩ := Files.pid1_dispatch inv.endpoint.pid1Process step observed rfl
  rw [nr] at dispatch
  obtain ⟨rs, choice, _, _, _, kernel, out⟩ := Files.create_dispatch layout inv.endpoint.noKvm
    active (layout.taskSpace t task) vm ptr flags mode dispatch
  obtain ⟨tasks, _, _⟩ := Files.open_dispatch_tables dispatch
  have live (t') (got : r.kernel.task? pid1 = some t') :
      t'.signalPending = false ∧ t'.rseq = none := by
    have source : s.external.task? pid1 = some t' := by
      simpa only [KernelData.task?, tasks] using got
    exact ⟨inv.endpoint.pid1Quiet.not_pending source, src.machine.childCalls.rseq pid1 t' source⟩
  have returned : Files.PageFrame (fun _ => True) r.kernel u.external :=
    Files.quiet_return_unregistered out live complete
  rw [returned.tree, kernel]
  obtain ⟨_, unchanged | created⟩ := Files.create_choice_files s.external rs choice
  · rw [unchanged]; exact old
  · obtain ⟨_,parent,name,_,_,_,_,_,md,_,_,_,_,changed⟩ := created
    rw [changed]
    intro why
    change ((s.external.fileSystem.contents.insert s.external.freshFile (.known 0 {}))[7]?) ≠ _
    rw [Std.TreeMap.getElem?_insert]
    split
    · intro no; cases no
    · exact old _

private theorem recordedWrite (k : KernelData) {n ps} (row : k.fileSystem.contents.get? 7 = some (.known n ps))
    (pos : Nat) (bytes : List UInt8) : RecordedModel (k.writeFile 7 pos bytes).fileSystem := by
  intro why
  cases bytes with
  | nil => change k.fileSystem.contents.get? 7 ≠ _; rw [row]; simp
  | cons x xs =>
    unfold KernelData.writeFile
    simp only [List.isEmpty_cons,Bool.false_eq_true,↓reduceIte,row]
    generalize writes : List.foldl _ _ _ = pair
    obtain ⟨store,pages⟩ := pair
    let size := max n (pos + (x :: xs).length)
    let next := {k with backing := store,fileSystem := k.fileSystem.setContents 7 (.known size pages)}
    have got : next.fileSystem.contents.get? 7 = some (.known size pages) := by
      simp [next,FileSystem.setContents,Std.TreeMap.get?_eq_getElem?]
    obtain ⟨p,hit,_⟩ := syncFile_keeps next got
    change (next.syncFile 7).fileSystem.contents.get? 7 ≠ _
    rw [hit]; simp

private theorem recordedModel {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s) :
    RecordedModel s.external.fileSystem := by
  apply SourceFacts.carriedEdges (X := fun _ u => RecordedModel u.external.fileSystem) _ _ inv src
  · intro b s ok loaded
    rw [(Files.boot_files loaded).1]
    intro why; change (none : Option FileContents) ≠ _; simp
  · intro h s w d u es inv src old step facts
    rcases facts.files.1 with unchanged | ⟨c,call,pid,which⟩
    · exact fun why => (unchanged.1 ▸ old why)
    · cases d <;> try contradiction
      case reply ans =>
        rcases which with ⟨nr,flags,_⟩ | ⟨nr,f,file,target⟩
        · rcases List.mem_cons.mp flags with create | trunc
          · exact recordedCreate inv src step call pid nr (BitVec.eq_of_toNat_eq create) old
          obtain ⟨_,frame,return_⟩ := truncate_reply_frame inv src step call pid nr (BitVec.eq_of_toNat_eq (List.mem_singleton.mp trunc))
          rw [return_.tree]
          intro why
          rcases frame.model with same | ⟨pages,zero⟩
          · rw [same]; exact old _
          · rw [zero]; simp
        · obtain ⟨v,k,last,_,_,same,effect,tree⟩ := write_out src.machine step call pid nr file target
          rw [tree]
          rcases effect with ⟨_,contents,_⟩ | ⟨sp,n,sz,ps,_,_,_,_,row,_,contents,_⟩
          · intro why; rw [contents,same]; exact old _
          · intro why; rw [contents]; exact recordedWrite k row _ _ why
      case resume tid ans =>
        have eq := pid1ModelResumes_holds inv src step ⟨c,call,pid,which⟩
        intro why; rw [← eq]; exact old _

/-- An open description of inode 7 has regular tmpfs metadata and a known
contents row. The allocator excludes stale descriptions before creation. -/
theorem modelWriteInode {h s w id f} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (found : s.external.openFiles.openFiles.get? id = some f) (target : f.target = .file 7) :
    ∃ md n ps, s.external.fileSystem.metadata.get? 7 = some md ∧ Files.WriterMetadata md ∧
      s.external.fileSystem.contents.get? 7 = some (.known n ps) := by
  have cursor := src.extra.modelCursor
  have used := cursor.refs.opened (id,f) (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr found)
  dsimp only at used
  rw [target] at used
  change 7 < s.external.fileSystem.nextFile at used
  cases row : s.external.fileSystem.metadata.get? 7 with
  | none => exact (Nat.lt_irrefl 7 ((cursor.absent row) ▸ used)).elim
  | some md =>
    have facts := src.machine.file7
    obtain ⟨c,contents⟩ := Option.isSome_iff_exists.mp (facts.metadataContents md row)
    cases c with
    | unknown why => exact (recordedModel inv src why contents).elim
    | known size pages => exact ⟨md,size,pages,rfl,facts.metadata _ row,contents⟩

end ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases
