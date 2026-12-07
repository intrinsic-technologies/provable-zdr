import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.ChildSyscallSite
import ProvableZdr.Gate.TraceProofs.PrefixReplies

/-! # The model and tokenizer files agree at a live engine site

`read` and `readv` of descriptors 3 and 4 copy out of the model or the tokenizer. Their replay
needs one fact about the two runs: each of the two files is a regular tmpfs file whose known
contents read back as the same bytes in the joint and the solo run. `ModelFilesAgreeAt` states
it at every live engine site. It has the shape of `Llama2c.Files.regular` (and of
`ExecFileLayout.regular`, `FileData`), trimmed to what the copies use. Both runs hold what the
solo launch state holds: the solo run because its file system stays unchanged along the live
prefix (`soloModelFiles`), the joint run by `JointModelFilesAt`. `modelFilesAgree` joins the two.

Inodes keep their IDs across the runs (`jointTarget`), so a descriptor naming the model or the
tokenizer in the solo run names the same file in the joint run (`jointFileTarget`). -/

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserPrelude LinuxUser.Syscalls LinuxUser.Syscalls.Files

/-- One run's file `id` is a regular tmpfs file whose known contents read back as exactly
`bytes`. -/
def RegularFileHolds (k : KernelData) (id : FileId) (bytes : List UInt8) : Prop :=
  ∃ metadata pages, k.fileSystem.metadata.get? id = some metadata ∧ metadata.kind = .regular ∧
    metadata.fileSystemType = some .tmpfs ∧
    k.fileSystem.contents.get? id = some (.known bytes.length pages) ∧
    FileContents.read (.known bytes.length pages) k.backing 0 bytes.length = some bytes

/-- Shared by the regular branches of `read` (`readHandlerOfInputs`) and `readv` (`readvHandlerOfInputs`): at every
live engine site the model and the tokenizer hold the same bytes in both runs. `modelFilesAgree`
proves it from the joint half `JointModelFilesAt`, and `Src.ModelFileJoint.modelFilesAgreeAt`
from the launch alone. -/
def ModelFilesAgreeAt (run : ChildRun) (loaded : KernelState) : Prop :=
  ∀ {j s jt st e past}, ChildSyscallSiteSrc run loaded j s jt st e → AdmittedEdges loaded past s →
    (∀ x ∈ past, Ladder.exitStatus? x.events = none) →
    ∀ id, id = soloPorts.model ∨ id = soloPorts.tokenizer →
      ∃ bytes, RegularFileHolds j.external id bytes ∧ RegularFileHolds s.external id bytes

/-- The joint half of `ModelFilesAgreeAt`: at every live engine site
the joint run's model and tokenizer hold what they hold in the solo launch state. -/
def JointModelFilesAt (run : ChildRun) (loaded : KernelState) : Prop :=
  ∀ {j s jt st e}, ChildSyscallSiteSrc run loaded j s jt st e →
    ∀ id, id = soloPorts.model ∨ id = soloPorts.tokenizer →
      ∃ bytes, RegularFileHolds loaded.external id bytes ∧ RegularFileHolds j.external id bytes

/-- The launch files hold the model and the tokenizer. -/
theorem holdsOfFiles {s : KernelState} {tid body m t} (files : Llama2c.Files s tid body m t) {id bytes}
    (which : (id = m ∧ bytes = Llama2c.ckptBytes body) ∨ (id = t ∧ bytes = Llama2c.tokBytes.toList)) :
    RegularFileHolds s.external id bytes := by
  obtain ⟨md,pages,found,reg,tmp,_,_,_,_,_,_,_,_,_,_,contents,_,read⟩ := files.regular id bytes which
  exact ⟨md,pages,found,reg,tmp,contents,read⟩

/-- Copy of `Quiet.Handlers.mem_pages_of_get`. -/
private theorem memPagesOfGet {fs : FileSystem} {file : FileId} {c : FileContents}
    (found : fs.contents.get? file = some c) {p : BackingStore.PageId} (hp : p ∈ c.pages) :
    p ∈ fs.pages := by
  unfold FileSystem.pages
  refine List.mem_flatMap.mpr ⟨(file, c), Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr ?_, hp⟩
  rw [← Std.TreeMap.get?_eq_getElem?]; exact found

/-- A file system unchanged in its tree and in the bytes of its file pages holds the same files. -/
theorem holdsUnchanged {k s : KernelState} (tree : s.external.fileSystem = k.external.fileSystem)
    (kept : ∀ page ∈ k.external.fileSystem.pages, ∀ offset, offset < BackingStore.pageSize →
      s.external.backing.read page offset = k.external.backing.read page offset)
    {id bytes} (held : RegularFileHolds k.external id bytes) : RegularFileHolds s.external id bytes := by
  obtain ⟨md,pages,found,reg,tmp,contents,read⟩ := held
  refine ⟨md,pages,by rw [tree]; exact found,reg,tmp,by rw [tree]; exact contents,?_⟩
  suffices point : ∀ i, FileContents.byte pages s.external.backing i = FileContents.byte pages k.external.backing i by
    simpa only [FileContents.read,point] using read
  intro i
  unfold FileContents.byte
  cases page : pages.get? (i / BackingStore.pageSize) with
  | none => rfl
  | some p =>
    have member : p ∈ (FileContents.known bytes.length pages).pages :=
      List.mem_map.mpr ⟨(_,p),Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr page,rfl⟩
    exact kept _ (memPagesOfGet contents member) _ (Nat.mod_lt _ (by decide))

/-- The solo half: along the live admitted prefix the file system stays the launch's. -/
theorem soloModelFiles {b req weights run loaded past s}
    (launch : runqLaunch gateElf b req weights run loaded) (safe : Llama2c.PrefixConfined engineElf)
    (hist : AdmittedEdges loaded past s) (live : ∀ x ∈ past, Ladder.exitStatus? x.events = none)
    {id bytes} (held : RegularFileHolds loaded.external id bytes) : RegularFileHolds s.external id bytes := by
  have fs := (ProvableZdr.Gate.LinuxLemmas.prefix_state (safe _ _ _ _ _ _ _ _ launch.2.1) (past.map Edge.decision)).files
  have cut := (extend_solo_prefix hist live []).1
  simp only [Ladder.trace,List.append_nil] at cut
  rw [cut] at fs
  exact holdsUnchanged fs.1 fs.2 held

/-- `ModelFilesAgreeAt` from its joint half. -/
theorem modelFilesAgree {b req weights run loaded}
    (launch : runqLaunch gateElf b req weights run loaded) (safe : Llama2c.PrefixConfined engineElf)
    (joint : JointModelFilesAt run loaded) : ModelFilesAgreeAt run loaded := by
  intro j s jt st e past site hist live id which
  obtain ⟨bytes,lh,jh⟩ := joint site id which
  exact ⟨bytes,jh,soloModelFiles launch safe hist live lh⟩

/-- A tmpfs file is not a devtmpfs file. -/
theorem tmpfs_not_devtmpfs {metadata : FileMetadata} (tmpfs : metadata.fileSystemType = some .tmpfs) :
    reachesDevtmpfsFile metadata = false := by
  simp only [reachesDevtmpfsFile,tmpfs,Option.any_some]
  rfl

/-- A descriptor that names a file in the solo run names the same file in the joint run. -/
theorem jointFileTarget {run loaded j s jt st e} (site : ChildSyscallSiteSrc run loaded j s jt st e)
    {fd} (used : fd ∈ ([0,1,2,3,4] : List Nat)) {sf : OpenFile} {id : FileId}
    (found : descriptorFile? s run.tid fd = some sf) (target : sf.target = .file id) :
    ∃ jf, descriptorFile? j run.tid fd = some jf ∧ jf.target = .file id := by
  have both := site.targets fd used
  rw [found,Option.map_some,target] at both
  obtain ⟨jf,jfound,jtarget⟩ := Option.map_eq_some_iff.mp both
  exact ⟨jf,jfound,by simpa [jointTarget] using jtarget⟩

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
