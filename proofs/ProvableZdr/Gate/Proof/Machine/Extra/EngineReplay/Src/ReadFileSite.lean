import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.ReadReject
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.ReturnEvent
import LinuxUserProofs.Process.ReadonlyFilePair
import ProvableZdr.Gate.TraceProofs.ChildReplyHandlers
import ProvableZdr.Gate.TraceProofs.PrefixReplies
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.ModelFileAgree
import ProvableZdr.Gate.TraceProofs.VectorReadDescriptor
import LinuxUserProofs.Memory.AddressSpace
import LinuxUserProofs.Memory.Regions
import LinuxUserProofs.Memory.Regions

/-! # The regular-file sites of the engine's scalar `read`

`readFileReply` replays a `read` of the model or the tokenizer from two regular-file read sites
(`RegularReadSite`). They are built here from the pieces each depends on:

- the descriptor readers both runs resolve (`readReaders`);
- the shared file fact (`RegularFileHolds`): the file is a regular tmpfs file holding the same
  bytes in both runs;
- the transfer range of the open description, whose offset both runs share (`readOffsetsAgree`).
  An invalid range returns `EINVAL` alike and unchanged on both runs (`readOffsetPair`);
- the destination: it does not follow the file's own pages, since every file region of the
  engine's space is private and read-only (`siteFileRegions`, from `PrefixSafe`), and the window the
  copy writes passes the access check (`AccessOk`, taken as an argument: the read handler splits on
  the standalone check and takes the joint one from the agreement of the two machines).
-/

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserPrelude LinuxUserProofs
open LinuxUser.Syscalls LinuxUser.Syscalls.Files LinuxUserProofs.VM LinuxUserProofs.EngineProjection

/-- The only file-backed regions of a space are private and read-only. A copy of
`EngineProjectionCases.ReadDestination.FileRegions`, whose module is not source-local. -/
def FileRegionsOnly (space : AddressSpace) : Prop :=
  ∀ (key : Nat) (region : AddressSpace.Region), space.regions[key]? = some region → ∀ page,
    region.kind.filePage? = some page → region.kind = .privateFile page ∧ region.permissions.write = false

/-- The region's permissions and file kind carry through its page-offset adjustment. A copy of
`ReadDestination.fileMapping`. -/
private theorem fileRegionMapping {space : AddressSpace} (regions : FileRegionsOnly space) {v m}
    (found : space.mapping? v = some m) {page} (file : m.kind.filePage? = some page) :
    m.kind = .privateFile page ∧ m.permissions.write = false := by
  unfold AddressSpace.mapping? at found
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at found
  obtain ⟨d,_,⟨key,r⟩,atRegion,rfl⟩ := found
  have hit := (LinuxUserProofs.Memory.Regions.region?_eq_some _ _ _ atRegion).1
  have atKey := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp hit
  change (r.kind.advance (v-key)).filePage? = some page at file
  change r.kind.advance (v-key) = .privateFile page ∧ r.permissions.write = false
  cases kind : r.kind <;> simp_all [AddressSpace.BackingKind.advance,AddressSpace.BackingKind.filePage?]
  all_goals first
    | exact (regions key r atKey _ (by rw [kind]; rfl)).2
    | have bad := (regions key r atKey _ (by rw [kind]; rfl)).1
      rw [kind] at bad
      contradiction

/-- No mapping of such a space is a shared file mapping. A copy of `ReadDestination.no_shared`. -/
private theorem noSharedMapping {sp : AddressSpace} (regions : FileRegionsOnly sp)
    {pair : Nat × AddressSpace.Mapping} (mem : pair ∈ sp.mappings.toList) (target : AddressSpace.FilePage)
    (flag : Bool) : pair.2.kind ≠ .sharedFile target flag := by
  intro shared
  have mapped := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp mem
  rw [LinuxUserProofs.Memory.getElem?_mappings] at mapped
  have impossible := (fileRegionMapping regions mapped (page := target) (by rw [shared]; rfl)).1
  rw [shared] at impossible
  contradiction

/-- A read into such a space does not follow the file's own pages. A copy of
`ReadDestination.scalar_separate`. -/
theorem separateOfRegions {k : KernelData} {ctx : ReadTransferContext} (regions : FileRegionsOnly ctx.space)
    (regular : ReadRegularContext k ctx) : regular.destinationFollowsSource = false := by
  apply Bool.eq_false_iff.mpr
  intro hazard
  obtain ⟨pair,mem,hit⟩ := List.any_eq_true.mp (Bool.and_eq_true_iff.mp hazard).2
  cases kind : pair.2.kind <;> simp only [kind] at hit <;> try contradiction
  exact noSharedMapping regions mem _ _ kind

/-- At a live site the selected spaces of both machines have only private read-only file regions:
the standalone one by `PrefixSafe` (its `mapped` clause), the joint one through the page relation,
which keeps the regions. The source-local form of `ReadDestination.fileRegions_at_pending`. -/
theorem siteFileRegions {run loaded j s jt st e past}
    (safe : Llama2c.PrefixSafe loaded run.tid soloPorts) (site : ChildSyscallSite run j s jt st e)
    (hist : AdmittedEdges loaded past s) (live : ∀ x ∈ past, Ladder.exitStatus? x.events = none) :
    (∀ space, j.external.currentSpace? = some space → FileRegionsOnly space) ∧
      (∀ space, s.external.currentSpace? = some space → FileRegionsOnly space) := by
  have cut := (extend_solo_prefix hist live []).1
  simp only [List.append_nil,Ladder.trace] at cut
  have mapped := (ProvableZdr.Gate.LinuxLemmas.prefix_state safe (past.map Edge.decision)).mapped
  rw [cut] at mapped
  obtain ⟨a,b,rho,left,right,pages⟩ := site.related.ext.pages
  have stask : s.external.currentTask? = some st := by
    simp [KernelData.currentTask?,site.solo.current,site.solo.found]
  have ss : s.external.space? st.space = some b := by
    simpa [KernelData.currentSpace?,stask] using right
  have solo : FileRegionsOnly b := by
    intro key r entry p file
    have only := (mapped st b site.solo.found ss).1 key r p entry file
    exact ⟨only.1,only.2.2.1⟩
  refine ⟨fun space hit => ?_,fun space hit => ?_⟩
  · obtain rfl := Option.some.inj (left.symm.trans hit)
    intro key r entry p file
    rw [pages.regions] at entry
    exact solo key r entry p file
  · obtain rfl := Option.some.inj (right.symm.trans hit)
    exact solo

/-- Recover the matching regular-file reader from the solo reader, the fd target comparison and
the common open-file flags. The `read` form of `readvReaders`. -/
theorem readReaders {run loaded j s jt st e} (site : ChildSyscallSiteSrc run loaded j s jt st e)
    (nr : (Engine.syscallNumber e.context).toNat = Llama2c.SYS_read)
    {sf inode} (hit : descriptorFile? s run.tid ((Engine.syscallArguments e.context).arg1.setWidth 32).toNat = some sf)
    (regular : sf.target = .file inode) (readable : sf.Readable) :
    (∃ jl : VectorReadDescriptor j.external (Engine.syscallArguments e.context), jl.file = inode) ∧
      (∃ sl : VectorReadDescriptor s.external (Engine.syscallArguments e.context), sl.file = inode) := by
  let fd := ((Engine.syscallArguments e.context).arg1.setWidth 32).toNat
  have range := readFdSet site.toChildSyscallSite nr
  have target := site.targets fd range
  rw [show descriptorFile? s run.tid fd = some sf from hit,Option.map_some,regular] at target
  obtain ⟨jf,jhit,jfile⟩ := Option.map_eq_some_iff.mp target
  simp only [descriptorFile?,site.solo.found,site.joint.found,Option.bind_eq_bind,Option.bind_some,
    Option.bind_eq_some_iff] at jhit hit
  obtain ⟨jtbl,ja,je,jd,jfAt⟩ := jhit
  obtain ⟨stbl,sa,se,sd,sfAt⟩ := hit
  have flags := (site.files.agree site.joint.found site.solo.found ja sa jd sd jfAt sfAt).2
  have jr : jf.Readable := by
    simpa only [OpenFile.Readable,OpenFile.hasFlag,flags] using readable
  obtain ⟨jspace,sspace,_,js,ss,_⟩ := site.related.ext.pages
  exact ⟨⟨⟨jtbl,jspace,⟨fd,je,jf,jd,jfAt⟩,inode,by simpa [KernelData.currentFileTable?,
    KernelData.currentTask?,site.joint.current,site.joint.found] using ja,js,rfl,jfile,jr⟩,rfl⟩,
    ⟨⟨stbl,sspace,⟨fd,se,sf,sd,sfAt⟩,inode,by simpa [KernelData.currentFileTable?,
    KernelData.currentTask?,site.solo.current,site.solo.found] using sa,ss,rfl,regular,readable⟩,rfl⟩⟩

/-- The two readers of one call share the offset of their open description. A copy of
`ReadvFileSite.readerOffsets` (`ReadvFileSite` imports `ReadPair` through `ReadvStdin`). -/
theorem readOffsetsAgree {run j s jt st e raw} (site : ChildSyscallSite run j s jt st e)
    (jl : VectorReadDescriptor j.external raw) (sl : VectorReadDescriptor s.external raw) :
    jl.desc.openFile.offset = sl.desc.openFile.offset := by
  have tabAt {k : KernelState} {t tab} (p : StartupCall.Pending k run.tid t e)
      (atTab : k.external.currentFileTable? = some tab) : k.external.fileTable? t.fileTable = some tab := by
    simpa only [KernelData.currentFileTable?,KernelData.currentTask?,p.current,p.found,Option.bind_some] using atTab
  have leftSlot : jl.table.descriptors[jl.desc.descriptor]? = some jl.desc.entry := jl.desc.descriptorPresent
  have rightSlot : sl.table.descriptors[jl.desc.descriptor]? = some sl.desc.entry := by
    rw [jl.number,← sl.number]; exact sl.desc.descriptorPresent
  exact (site.files.agree site.joint.found site.solo.found (tabAt site.joint jl.selectedTable)
    (tabAt site.solo sl.selectedTable) leftSlot rightSlot jl.desc.openFilePresent sl.desc.openFilePresent).1

/-- The file context of a scalar `read` at a descriptor reader over a known file. -/
def readFileOf {k : KernelData} {raw : RawArguments} (reader : VectorReadDescriptor k raw)
    (metadata : FileMetadata) (present : k.fileSystem.metadata.get? reader.file = some metadata)
    (range : TransferRangeValid reader.desc.openFile.offset raw.arg3.toNat) :
    Read.FileTarget.Context k reader.table where
  toFileContext := FileContext.mk reader.desc reader.file metadata reader.target present
  space := reader.space
  buffer := raw.arg2.toNat
  request := raw.arg3.toNat
  readable := reader.read
  rangeValid := range

/-- A scalar `read` of a regular file whose offset and count make no valid transfer range returns
`EINVAL` on the unchanged kernel, after the file checks. The `EINVAL` form of
`read_range_failure_reply`. -/
private theorem offsetRejectedRun (k : KernelData) (raw : RawArguments) {table : FileTable}
    (c : FileContext k table) (space : AddressSpace) (tableFound : k.currentFileTable? = some table)
    (spaceFound : k.currentSpace? = some space) (descriptor : c.descriptor = (raw.arg1.setWidth 32).toNat)
    (readable : OpenFile.Readable c.openFile)
    (userRange : AddressSpace.isUserRange raw.arg2.toNat raw.arg3.toNat = true)
    (invalid : ¬TransferRangeValid c.openFile.offset raw.arg3.toNat)
    (notDevice : c.metadata.kind.specialDevice? = none) (notDevtmpfs : reachesDevtmpfsFile c.metadata = false)
    (answers : List Answer) (cpu : CpuInfo) :
    (Read.execute (Read.Arguments.decode raw)).run ⟨k,answers,[],some [],cpu⟩ =
      .ok (.returns Errno.EINVAL.result,⟨k,answers,[],some [],cpu⟩) := by
  have desc := descriptorContext_run k table c.descriptor c.entry c.openFile
    (⟨k,answers,[],some [],cpu⟩ : Context) c.descriptorPresent c.openFilePresent
  have file : fileContext? k c.toDescriptorContext = some c := fileContext_selected _
  have readableEq : c.openFile.readable? = some ⟨readable⟩ := by simp [OpenFile.readable?, readable]
  have notDevice' : c.metadata.kind.specialDevice?.isSome = false := by rw [notDevice]; rfl
  have core (arguments : Read.Arguments) (descriptor : c.descriptor = arguments.descriptor.toNat)
      (buffer : arguments.buffer = raw.arg2) (count : arguments.count = raw.arg3) :
      (Read.execute arguments).run ⟨k,answers,[],some [],cpu⟩ =
        .ok (.returns Errno.EINVAL.result,⟨k,answers,[],some [],cpu⟩) := by
    simp only [Read.execute, getFileTable, getAddressSpace,
      StateT.run_bind, StateT.run_get, pure_bind, tableFound, StateT.run_pure,
      spaceFound, ← descriptor, desc]
    have range : AddressSpace.isUserRange arguments.buffer.toNat arguments.count.toNat = true := by
      rw [buffer,count]; exact userRange
    simp only [checkRead, readableEq, transferSupport, c.targetIsFile, OpenTarget.properties,
      range, dite_true, pure_bind]
    unfold FileOperations.read
    split <;> rename_i target <;> rw [c.targetIsFile] at target <;> try (cases target; done)
    cases target
    unfold Read.executeFile
    simp only [file, gapOnDeviceNodeOrDevtmpfsFile, notDevice', notDevtmpfs, Bool.false_eq_true,
      ↓reduceIte, pure_bind, readableEq]
    have bounds : transferRange? c.openFile.offset arguments.count.toNat = none := by
      simp only [transferRange?, count, invalid, ↓reduceDIte]
    rw [bounds]
    rfl
  exact core (Read.Arguments.decode raw) descriptor rfl rfl

private theorem offsetRejectedOn {k : KernelState} {tid t e raw} (reader : VectorReadDescriptor k.external raw)
    (pending : StartupCall.Pending k tid t e) {metadata : FileMetadata}
    (present : k.external.fileSystem.metadata.get? reader.file = some metadata)
    (regular : metadata.kind = .regular) (notDevtmpfs : reachesDevtmpfsFile metadata = false)
    (userRange : AddressSpace.isUserRange raw.arg2.toNat raw.arg3.toNat = true)
    (invalid : ¬TransferRangeValid reader.desc.openFile.offset raw.arg3.toNat)
    (answers : List Answer) (cpu : CpuInfo) :
    Syscalls.execute k.external Read.number raw answers cpu =
      if answers = [] then .ok ⟨.returns Errno.EINVAL.result,k.external,[]⟩ else .error (.input .extra) := by
  have ran := offsetRejectedRun k.external raw (FileContext.mk reader.desc reader.file metadata reader.target present)
    reader.space reader.selectedTable reader.selectedSpace reader.number reader.read userRange invalid
    (by change metadata.kind.specialDevice? = none; rw [regular]; rfl) notDevtmpfs answers cpu
  have active : k.external.currentTask?.isSome = true := by
    simp [KernelData.currentTask?,pending.current,pending.found]
  exact runOutcome_release_rest _ _ answers answers _ _
    (growingStacks_run_ok _ ⟨k.external,answers,[],none,cpu⟩ _ _ ran) pending.kvm.allKvmReferenced active

/-- An overflowing transfer range on the model or the tokenizer replies `EINVAL` alike and
unchanged on both runs. -/
theorem readOffsetPair {b req weights run loaded j s jt st e past answers finish events}
    (launch : runqLaunch gateElf b req weights run loaded) (ready : Sub.GenModel.EngineUserReady)
    (site : ChildSyscallSite run j s jt st e) (nr : (Engine.syscallNumber e.context).toNat = Llama2c.SYS_read)
    (hist : AdmittedEdges loaded past s) (live : ∀ x ∈ past, Ladder.exitStatus? x.events = none)
    (jl : VectorReadDescriptor j.external (Engine.syscallArguments e.context))
    (sl : VectorReadDescriptor s.external (Engine.syscallArguments e.context)) {bytes : List UInt8}
    (jh : RegularFileHolds j.external jl.file bytes) (sh : RegularFileHolds s.external sl.file bytes)
    (userRange : AddressSpace.isUserRange (Engine.syscallArguments e.context).arg2.toNat
      (Engine.syscallArguments e.context).arg3.toNat = true)
    (invalid : ¬TransferRangeValid jl.desc.openFile.offset (Engine.syscallArguments e.context).arg3.toNat)
    (actual : Engine.step P j (.reply answers) = .next finish events) : ReplyPair run j s finish answers events := by
  have sinvalid : ¬TransferRangeValid sl.desc.openFile.offset (Engine.syscallArguments e.context).arg3.toNat := by
    rw [← readOffsetsAgree site jl sl]; exact invalid
  obtain ⟨jmd,_,jpresent,jregular,jtmpfs,_⟩ := jh
  obtain ⟨smd,_,spresent,sregular,stmpfs,_⟩ := sh
  exact readUnchangedPair site Read.number Errno.EINVAL.result answers
    ((maskedSyscallNumber e).trans (BitVec.eq_of_toNat_eq nr))
    (eventOfReturn launch ready site hist live site.solo.current)
    (offsetRejectedOn jl site.joint jpresent jregular (tmpfs_not_devtmpfs jtmpfs) userRange invalid _ _)
    (offsetRejectedOn sl site.solo spresent sregular (tmpfs_not_devtmpfs stmpfs) userRange sinvalid _ _) actual

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
