import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.GrowCopy
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.ReadFileSite
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.TrapFiles
import LinuxUserProofs.Process.RegularReadChoice

/-! # A regular-file `read`, paired through every stack growth

A `read` of the model or the tokenizer checks the window it may copy, reads its choice from the
answers, and copies the file's bytes (`Read.executeFile`). When the check reaches the stack growth
window, both machines extend the stack and run the call again (`growRetryReplyInv`). The second
attempt reads the file on the grown kernels. Two facts of the first attempt have to hold there:

* the standalone space has only private read-only file regions (`regionsAfterGrow`): a growth
  copies the kind and the permissions of the mapping above it;
* the file holds the same bytes (`holdsKept`): a growth clears fresh pages only, and the file's
  pages lie below the allocation cursor (`InodeAllocated`).

`FileRound` carries both through the attempts. `fileRead_step` pairs one attempt, with no access
fact of either machine. `fileReadGrowing` is the reply. -/

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserPrelude LinuxUser.Syscalls LinuxUser.Syscalls.Files
open LinuxUserProofs LinuxUserProofs.EngineProjection LinuxUserProofs.VM
open WriteCopy (Step failures)

/-! ## File regions after a growth -/

/-- A file-backed region is private and read-only. -/
private def RegionOk (kind : AddressSpace.BackingKind) (perm : AddressSpace.Permissions) : Prop :=
  ∀ page, kind.filePage? = some page → kind = .privateFile page ∧ perm.write = false

private theorem regionAdvance {kind perm} (h : RegionOk kind perm) (offset : Nat) :
    RegionOk (kind.advance offset) perm := by
  intro p atFile
  cases kind <;> simp_all [AddressSpace.BackingKind.advance,AddressSpace.BackingKind.filePage?,RegionOk]

private theorem regionPiece {key f start count : Nat} {r q : AddressSpace.Region}
    (h : RegionOk r.kind r.permissions) (piece : (key,q) ∈ AddressSpace.Region.outside r f start count) :
    RegionOk q.kind q.permissions := by
  by_cases far : f+r.pageCount ≤ start ∨ start+count ≤ f
  · rw [VM.outside_of_apart r far] at piece
    cases List.mem_singleton.mp piece
    exact h
  simp [AddressSpace.Region.outside,far] at piece
  rcases piece with left | right
  · rw [left.2.2]
    exact regionAdvance h _
  · rw [right.2.2]
    exact regionAdvance h _

/-- A copy of `ReadDestination.mapped`, whose module is not source-local. -/
private theorem regionsMapped {sp : AddressSpace} {start base n perm kind} (old : FileRegionsOnly sp)
    (added : RegionOk kind perm) : FileRegionsOnly (sp.mapPages start base n perm kind true) := by
  intro key r atKey
  by_cases zero : n = 0
  · subst n
    exact old key r (by simpa [AddressSpace.mapPages,AddressSpace.mapRegion] using atKey)
  by_cases same : key = start
  · subst key
    unfold AddressSpace.mapPages at atKey
    rw [VM.mapRegion_regions _ _ _ _ zero,Std.TreeMap.getElem?_insert_self] at atKey
    cases atKey; exact added
  obtain ⟨j,q,orig,piece⟩ := (privconst% LinuxUserProofs.VM.StackGrowth LinuxUserProofs.VM.mapPages_region_origin)
    sp start base n perm kind true zero key r atKey same
  exact regionPiece (old j q orig) piece

set_option quotPrecheck false in
local notation "stackMerged" => privconst% LinuxUserProofs.Process.StackGrowthPages LinuxUserProofs.EngineProjection.mergedRegions

/-- A copy of `ReadDestination.merge`. -/
private theorem regionsMerged {sp : AddressSpace} (h : FileRegionsOnly sp) (start n : Nat) :
    FileRegionsOnly {sp with regions := stackMerged sp.regions start n} := by
  intro key r found
  change (stackMerged sp.regions start n)[key]? = some r at found
  rw [merged_stack_files] at found
  split at found
  · rename_i added previous left right
    dsimp only at found
    split at found
    · exact h key r found
    · rw [Std.TreeMap.getElem?_insert] at found
      split at found
      · cases found; exact h start added left
      · rw [Std.TreeMap.getElem?_erase] at found
        split at found <;> first | contradiction | exact h key r found
  · exact h key r found

/-- A stack growth copies the kind and the permissions of the mapping above it, so the grown space
has only private read-only file regions when the space had. -/
theorem regionsAfterGrow {k : KernelData} {id : AddressSpaceId} {sp : AddressSpace}
    (found : k.space? id = some sp) (regions : FileRegionsOnly sp) (start count : Nat)
    {m : AddressSpace.Mapping} (top : k.mappingAt? id ((start+count)*BackingStore.pageSize) = some m)
    {grown : AddressSpace}
    (after : (StackGrowth.grow k id start count m.permissions m.kind).space? id = some grown) :
    FileRegionsOnly grown := by
  have mapping : sp.mapping? ((start+count)*BackingStore.pageSize / BackingStore.pageSize) = some m := by
    simpa only [KernelData.mappingAt?,found,Option.bind_some,AddressSpace.mappingAt?] using top
  have added : RegionOk m.kind m.permissions := fun _ file =>
    (privconst% ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.ReadFileSite
      ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.fileRegionMapping) regions mapping file
  by_cases zero : count = 0
  · subst count
    have same : (StackGrowth.grow k id start 0 m.permissions m.kind).space? id = some sp := by
      simpa only [StackGrowth.grow,beq_self_eq_true,ite_true] using found
    cases Option.some.inj (after.symm.trans same)
    exact regions
  · obtain ⟨atNew,_⟩ :=
      (privconst% LinuxUserProofs.Process.StackGrowthPages LinuxUserProofs.EngineProjection.growSpace)
        found start count m.permissions m.kind zero
    cases Option.some.inj (after.symm.trans atNew)
    exact regionsMerged (regionsMapped regions added) _ _

/-! ## File bytes after a growth -/

/-- The pages below `bound` hold in `new` the bytes they hold in `old`. -/
def BytesKept (bound : Nat) (old new : BackingStore) : Prop :=
  ∀ page offset, page < bound → offset < BackingStore.pageSize → new.read page offset = old.read page offset

/-- A file whose pages lie below the allocation cursor holds the same bytes on a kernel with the
same file tree and the same bytes below that cursor. -/
theorem holdsKept {k u : KernelData} {id : FileId} {bytes : List UInt8} (held : RegularFileHolds k id bytes)
    (low : InodeAllocated k id) (tree : u.fileSystem = k.fileSystem)
    (kept : BytesKept k.backing.nextPage k.backing u.backing) : RegularFileHolds u id bytes := by
  obtain ⟨md,pages,found,reg,tmp,contents,read⟩ := held
  refine ⟨md,pages,by rw [tree]; exact found,reg,tmp,by rw [tree]; exact contents,?_⟩
  suffices point : ∀ i, FileContents.byte pages u.backing i = FileContents.byte pages k.backing i by
    simpa only [FileContents.read,point] using read
  intro i
  unfold FileContents.byte
  cases page : pages.get? (i / BackingStore.pageSize) with
  | none => rfl
  | some p =>
    exact kept p _ (low contents (by rw [← Std.TreeMap.get?_eq_getElem?]; exact page))
      (Nat.mod_lt _ (by decide))

/-- What the attempts of a file read keep beyond the child relation: the standalone space has only
private read-only file regions, and the pages below the site's cursors keep their bytes. -/
structure FileRound (sid : AddressSpaceId) (j0 s0 kj ks : KernelData) : Prop where
  regions : ∀ sp, ks.space? sid = some sp → FileRegionsOnly sp
  jcursor : j0.backing.nextPage ≤ kj.backing.nextPage
  scursor : s0.backing.nextPage ≤ ks.backing.nextPage
  jbytes : BytesKept j0.backing.nextPage j0.backing kj.backing
  sbytes : BytesKept s0.backing.nextPage s0.backing ks.backing

/-- The site's kernels: the standalone regions by `PrefixSafe` (`siteFileRegions`). -/
theorem FileRound.start {run loaded j s jt st e past}
    (safe : Llama2c.PrefixSafe loaded run.tid soloPorts) (site : ChildSyscallSite run j s jt st e)
    (hist : AdmittedEdges loaded past s) (live : ∀ x ∈ past, Ladder.exitStatus? x.events = none) :
    FileRound st.space j.external s.external j.external s.external := by
  obtain ⟨_,sregions⟩ := siteFileRegions safe site hist live
  refine ⟨fun sp found => sregions sp ?_,Nat.le_refl _,Nat.le_refl _,fun _ _ _ _ => rfl,fun _ _ _ _ => rfl⟩
  simp [KernelData.currentSpace?,KernelData.currentTask?,site.solo.current,site.solo.found,found]

/-- Both machines install a stack extension. -/
theorem FileRound.grow {jid sid : AddressSpaceId} {j0 s0 kj ks : KernelData}
    (h : FileRound sid j0 s0 kj ks) (first count : Nat) {m n : AddressSpace.Mapping}
    (top : ks.mappingAt? sid ((first+count)*BackingStore.pageSize) = some n) :
    FileRound sid j0 s0 (StackGrowth.grow kj jid first count m.permissions m.kind)
      (StackGrowth.grow ks sid first count n.permissions n.kind) := by
  refine ⟨fun sp found => ?_,?_,?_,?_,?_⟩
  · obtain ⟨old,atOld,_⟩ := Option.bind_eq_some_iff.mp top
    exact regionsAfterGrow atOld (h.regions old atOld) first count top found
  · rw [VM.stackGrowth_nextPage]
    exact Nat.le_trans h.jcursor (Nat.le_add_right _ _)
  · rw [VM.stackGrowth_nextPage]
    exact Nat.le_trans h.scursor (Nat.le_add_right _ _)
  · intro page offset low off
    rw [VM.stackGrowth_read_below kj jid first count page offset _ _ (Nat.lt_of_lt_of_le low h.jcursor) off]
    exact h.jbytes page offset low off
  · intro page offset low off
    rw [VM.stackGrowth_read_below ks sid first count page offset _ _ (Nat.lt_of_lt_of_le low h.scursor) off]
    exact h.sbytes page offset low off

/-! ## One attempt -/

/-- One machine's regular-file `read`: the descriptor, the destination and the file, before the
access check of the destination. `RegularReadSite` without its `access`. -/
structure FileReadAt (k : KernelData) (raw : RawArguments) where
  table : FileTable
  file : Read.FileTarget.Context k table
  regular : ReadRegularContext k file.toTransfer
  tableFound : k.currentFileTable? = some table
  spaceFound : k.currentSpace? = some file.space
  descriptor : file.descriptor = (raw.arg1.setWidth 32).toNat
  buffer : file.buffer = raw.arg2.toNat
  request : file.request = raw.arg3.toNat
  userRange : AddressSpace.isUserRange file.buffer file.request = true
  notDevtmpfs : reachesDevtmpfsFile file.metadata = false
  /-- The direct-I/O guard (lean-x86), as `RegularReadSite.direct`. -/
  direct : (file.openFile.hasFlag OpenFlags.O_DIRECT &&
    !(implementationOf file.metadata).any (·.buffersDirectIo)) = false
  separate : regular.destinationFollowsSource = false

/-- The `read` after its lookups: the access check of the window it may copy, the choice of the
answers, the copy. -/
def FileReadAt.body {k : KernelData} {raw : RawArguments} (site : FileReadAt k raw) : SysM Outcome :=
  checkUserAccess .write site.file.buffer
      (transferBound site.file.request (site.regular.size - site.file.openFile.offset) site.file.request) >>=
    fun _ => readTransferChoice "read" .current k site.file.toTransfer (some site.regular) >>=
      fun choice => Outcome.returns <$> Read.effect k (.file site.file) choice

/-- `read` of a regular file is the check of its window, its choice, then its effect. A copy of
`VM.read_dispatch` that keeps the check. -/
private theorem readChecked (k : KernelData) (args : Read.Arguments) (answers : List Answer)
    (growths : Option (List (AddressSpaceId × Nat))) (cpu : CpuInfo)
    {table : FileTable} (c : Read.FileTarget.Context k table)
    (regular : ReadRegularContext k c.toTransfer)
    (tableFound : k.currentFileTable? = some table)
    (spaceFound : k.currentSpace? = some c.space)
    (descriptor : c.descriptor = args.descriptor.toNat)
    (buffer : c.buffer = args.buffer.toNat) (request : c.request = args.count.toNat)
    (userRange : AddressSpace.isUserRange c.buffer c.request = true)
    (notDevtmpfs : reachesDevtmpfsFile c.metadata = false)
    (direct : (c.openFile.hasFlag OpenFlags.O_DIRECT &&
      !(implementationOf c.metadata).any (·.buffersDirectIo)) = false)
    (separate : regular.destinationFollowsSource = false) :
    (Read.execute args).run ⟨k, answers, [], growths, cpu⟩ =
      (checkUserAccess .write c.buffer
          (transferBound c.request (regular.size - c.openFile.offset) c.request) >>=
        fun _ => readTransferChoice "read" .current k c.toTransfer (some regular) >>=
          fun choice => Outcome.returns <$> Read.effect k (.file c) choice : SysM Outcome).run
        ⟨k, answers, [], growths, cpu⟩ := by
  have desc := descriptorContext_run k table c.descriptor c.entry c.openFile
    (⟨k, answers, [], growths, cpu⟩ : Context) c.descriptorPresent c.openFilePresent
  have file : fileContext? k c.toDescriptorContext = some c.toFileContext := fileContext_selected _
  have readable : c.openFile.readable? = some ⟨c.readable⟩ := by
    simp [OpenFile.readable?, c.readable]
  have kind := regular.regular
  change c.metadata.kind = .regular at kind
  have notDevice : c.metadata.kind.specialDevice?.isSome = false := by
    rw [kind]
    rfl
  have selected := (privconst% LinuxUserProofs.VM.ReadFile LinuxUserProofs.VM.selected_regular) regular
  simp only [Read.execute, getFileTable, getAddressSpace,
    StateT.run_bind, StateT.run_get, pure_bind, tableFound, StateT.run_pure,
    spaceFound, ← descriptor, desc]
  simp only [checkRead, readable, transferSupport, c.targetIsFile, OpenTarget.properties,
    ← buffer, ← request, userRange, dite_true, pure_bind]
  unfold FileOperations.read
  split <;> rename_i target <;> rw [c.targetIsFile] at target <;> try (cases target; done)
  cases target
  unfold Read.executeFile
  simp only [file, gapOnDeviceNodeOrDevtmpfsFile, notDevice, notDevtmpfs, Bool.false_eq_true,
    ↓reduceIte, pure_bind, readable]
  split
  rotate_left
  · rename_i absent
    have validRaw : TransferRangeValid c.openFile.offset args.count.toNat := by
      rw [← request]
      exact c.rangeValid
    simp [transferRange?, validRaw] at absent
    exact False.elim (absent ⟨True.intro⟩)
  rename_i valid available
  have contextEq : ({ toFileContext := c.toFileContext, space := c.space, buffer := args.buffer.toNat, request := args.count.toNat, readable := c.readable, rangeValid := valid.down } : Read.FileTarget.Context k table) = c := by
    cases c
    simp_all
  rw [contextEq]
  simp only [kind, reduceBEq, Bool.false_eq_true, ↓reduceIte, selected, Option.any_some, separate,
    ProvableZdr.Gate.LinuxLemmas.gapOnDirectTransfer_pass "read" c.toFileContext direct, pure_bind]
  rfl

theorem FileReadAt.run {k : KernelData} {raw : RawArguments} (site : FileReadAt k raw) (answers : List Answer)
    (growths : Option (List (AddressSpaceId × Nat))) (cpu : CpuInfo) :
    (Read.execute (Read.Arguments.decode raw)).run ⟨k,answers,[],growths,cpu⟩ =
      site.body.run ⟨k,answers,[],growths,cpu⟩ :=
  readChecked k (Read.Arguments.decode raw) answers growths cpu site.file site.regular site.tableFound
    site.spaceFound site.descriptor site.buffer site.request site.userRange site.notDevtmpfs site.direct
    site.separate

/-- What a paired regular-file `read` leaves: one choice on both machines, the page relation on
the new backing stores, and no allocation cursor moved back. -/
def FileReadPost (rho : PageRenaming) (a b : AddressSpace) {j s : KernelData} {raw : RawArguments}
    (left : FileReadAt j raw) (right : FileReadAt s raw) (x : Outcome) (kj ks : KernelData) : Prop :=
  ∃ c : ReadChoiceView, x = .returns c.value ∧ kj = c.after left.file kj.backing ∧
    ks = c.after right.file ks.backing ∧ ChildSpace rho a b kj.backing ks.backing ∧
    j.backing.nextPage ≤ kj.backing.nextPage ∧ s.backing.nextPage ≤ ks.backing.nextPage

private theorem regularOne {k c} (r s : ReadRegularContext k c) : r = s := by
  obtain ⟨size,pages,kind,contents,bound,boundEq⟩ := r
  obtain ⟨size',pages',_,contents',bound',boundEq'⟩ := s
  obtain ⟨rfl,rfl⟩ := FileContents.known.inj (Option.some.inj (contents.symm.trans contents'))
  obtain rfl := boundEq.trans boundEq'.symm
  rfl

private theorem faultQuiet (a b c d : Nat) :
    Stop.copyFaultWithinWritablePrefix ≠ .input (.grewStack a b c d) := by
  unfold Stop.copyFaultWithinWritablePrefix
  nofun

private theorem packetCases {position : TransferPosition} {j s : Syscalls.Context} {a b : ReadTransferContext}
    {l : Except Stop (ReadChoice j.kernel a position × Syscalls.Context)}
    {r : Except Stop (ReadChoice s.kernel b position × Syscalls.Context)}
    (pair : ReadPacketPair position j s a b l r) :
    (∃ stop, l = .error stop ∧ r = .error stop) ∨
      ∃ x y rest, viewReadChoice x = viewReadChoice y ∧ l = .ok (x,{j with answers := rest}) ∧
        r = .ok (y,{s with answers := rest}) := by
  cases pair with
  | refused stop => exact .inl ⟨stop,rfl,rfl⟩
  | parsed same => exact .inr ⟨_,_,_,same,rfl,rfl⟩

/-- A paired parse of the read's choice is a paired step that keeps both kernels. -/
private theorem stepOfPacket {ji si : AddressSpaceId} {cpu : CpuInfo} {kj ks : KernelData}
    {a b : ReadTransferContext} {rest : List Answer} {now : List Nat}
    {l : Except Stop (ReadChoice kj a .current × Syscalls.Context)}
    {r : Except Stop (ReadChoice ks b .current × Syscalls.Context)}
    (pair : ReadPacketPair .current ⟨kj,rest,[],failures ji now,cpu⟩ ⟨ks,rest,[],failures si now,cpu⟩ a b l r)
    (quiet : ∀ stop, l = .error stop → ∀ w x y z, stop ≠ .input (.grewStack w x y z)) :
    Step ji si cpu (fun x y u v => viewReadChoice x = viewReadChoice y ∧ u = kj ∧ v = ks) l r := by
  rcases packetCases pair with ⟨stop,rfl,rfl⟩ | ⟨x,y,after,same,rfl,rfl⟩
  · exact .refused _ _ (quiet stop rfl)
  · exact .both _ _ _ _ now _ ⟨same,rfl,rfl⟩

/-- **One attempt of a regular-file `read`, paired.** The check of the window is paired by the
page relation, and a growth restarts the call on both machines. Both machines parse the same
choice, and copy the same bytes through renamed pages. -/
theorem fileRead_step {rho a b} {j s : KernelData} {jt st : Task} {cpu : CpuInfo} {raw : RawArguments}
    (frame : CopyFrame rho a b j s jt st) (pages : ChildSpace rho a b j.backing s.backing)
    (left : FileReadAt j raw) (right : FileReadAt s raw)
    (size : left.regular.size = right.regular.size)
    (offset : left.file.openFile.offset = right.file.openFile.offset)
    (contents : (FileContents.known left.regular.size left.regular.pages).read j.backing 0 left.regular.size =
      (FileContents.known right.regular.size right.regular.pages).read s.backing 0 right.regular.size)
    (answers : List Answer) («ends» : List Nat) :
    Step jt.space st.space cpu (fun x y kj ks => x = y ∧ FileReadPost rho a b left right x kj ks)
      ((Read.execute (Read.Arguments.decode raw)).run ⟨j,answers,[],failures jt.space «ends»,cpu⟩)
      ((Read.execute (Read.Arguments.decode raw)).run ⟨s,answers,[],failures st.space «ends»,cpu⟩) := by
  have jsel : j.currentSpace? = some a := by
    simp only [KernelData.currentSpace?,frame.jtask,Option.bind_some,frame.jspace]
  have ssel : s.currentSpace? = some b := by
    simp only [KernelData.currentSpace?,frame.stask,Option.bind_some,frame.sspace]
  have ja : left.file.space = a := Option.some.inj (left.spaceFound.symm.trans jsel)
  have sb : right.file.space = b := Option.some.inj (right.spaceFound.symm.trans ssel)
  have address : left.file.buffer = right.file.buffer := left.buffer.trans right.buffer.symm
  have request : left.file.request = right.file.request := left.request.trans right.request.symm
  have jfiles : PrivateFilesReadOnly a := by simpa only [PrivateFilesReadOnly,pages.regions] using frame.files
  have window : transferBound right.file.request (right.regular.size - right.file.openFile.offset)
      right.file.request = transferBound left.file.request (left.regular.size - left.file.openFile.offset)
        left.file.request := by
    rw [size,offset,request]
  rw [left.run,right.run]
  unfold FileReadAt.body
  rw [window,← address]
  apply Step.bind (WriteCopy.checkUserAccess_at pages frame.jspace frame.sspace frame.jtask frame.stask
    frame.ja frame.sa frame.limits frame.minimum frame.gap .write _ _ answers «ends» cpu)
  rintro ⟨⟩ ⟨⟩ kj ks now rest ⟨hj,hs⟩
  obtain rfl := hj.symm
  obtain rfl := hs.symm
  have choice : Step jt.space st.space cpu
      (fun x y kj ks => viewReadChoice x = viewReadChoice y ∧ kj = j ∧ ks = s)
      ((readTransferChoice "read" .current j left.file.toTransfer (some left.regular)).run
        ⟨j,rest,[],failures jt.space now,cpu⟩)
      ((readTransferChoice "read" .current s right.file.toTransfer (some right.regular)).run
        ⟨s,rest,[],failures st.space now,cpu⟩) := by
    have spaces : ChildSpace rho left.file.toTransfer.space right.file.toTransfer.space j.backing s.backing := by
      change ChildSpace rho left.file.space right.file.space _ _
      rw [ja,sb]
      exact pages
    have pair := paired_read_choice "read" .current (j := ⟨j,rest,[],failures jt.space now,cpu⟩)
      (s := ⟨s,rest,[],failures st.space now,cpu⟩) left.regular right.regular rfl request offset size
      (regular_read_bound spaces left.regular right.regular size request offset address)
    have every : (∃ err, NotGrowth err ∧
          (readTransferChoice "read" .current j left.file.toTransfer (some left.regular)).run
            ⟨j,rest,[],failures jt.space now,cpu⟩ = .error (.input err)) ∨
        ∃ picked after, (readTransferChoice "read" .current j left.file.toTransfer (some left.regular)).run
          ⟨j,rest,[],failures jt.space now,cpu⟩ = .ok (picked,⟨j,after,[],failures jt.space now,cpu⟩) :=
      (privconst% LinuxUserProofs.VM.ReadFile LinuxUserProofs.VM.read_choice_every) j left.file left.regular rest
    refine stepOfPacket pair (fun stop bad => ?_)
    rcases every with ⟨err,quiet,refused⟩ | ⟨_,_,good⟩
    · obtain rfl := Except.error.inj (bad.symm.trans refused)
      exact fun w x y z h => quiet w x y z (Stop.input.inj h)
    · rw [good] at bad
      cases bad
  apply Step.bind choice
  rintro x y kj ks later tail ⟨same,hj,hs⟩
  obtain rfl := hj.symm
  obtain rfl := hs.symm
  have store (n : Nat) (jr : ReadRegularContext j left.file.toTransfer)
      (sr : ReadRegularContext s right.file.toTransfer) :
      Option.Rel (fun u v => u = {j with backing := u.backing} ∧ v = {s with backing := v.backing} ∧
          ChildSpace rho a b u.backing v.backing ∧ u.backing.nextPage = j.backing.nextPage ∧
          v.backing.nextPage = s.backing.nextPage)
        (j.copyToUser left.file.buffer (readTransferBytes j jr n))
        (s.copyToUser right.file.buffer (readTransferBytes s sr n)) := by
    obtain rfl := regularOne left.regular jr
    obtain rfl := regularOne right.regular sr
    rw [regular_read_bytes left.regular right.regular size offset contents n,address,
      jfiles.copyToUser frame.jtask frame.jspace,frame.files.copyToUser frame.stask frame.sspace]
    have stored := pages.writeBytes frame.ja frame.sa right.file.buffer (readTransferBytes s right.regular n)
    generalize hx : a.writeBytes j.backing right.file.buffer (readTransferBytes s right.regular n) = xs at stored ⊢
    generalize hy : b.writeBytes s.backing right.file.buffer (readTransferBytes s right.regular n) = ys at stored ⊢
    cases stored with
    | none => exact .none
    | some rel => exact .some ⟨rfl,rfl,rel,writeBytes_nextPage hx,writeBytes_nextPage hy⟩
  rw [StateT.run_map,StateT.run_map]
  cases x <;> cases y <;> simp only [viewReadChoice] at same <;> try contradiction
  case failedBeforeTransfer.failedBeforeTransfer p q =>
    obtain rfl := ReadChoiceView.failed.inj same
    exact .both _ _ _ _ later _ ⟨rfl,.failed p,rfl,rfl,rfl,pages,Nat.le_refl _,Nat.le_refl _⟩
  case transferred.transferred p q =>
    have equal := ReadChoiceView.transferred.inj same
    have paired := store p.count.val p.regular q.regular
    have jeff : (Read.effect j (.file left.file) (.transferred p)).run ⟨j,tail,[],failures jt.space later,cpu⟩ =
        match j.copyToUser left.file.buffer (readTransferBytes j p.regular p.count.val) with
        | none => .error .copyFaultWithinWritablePrefix
        | some u => .ok (BitVec.ofNat 64 p.count.val,⟨u.setOpenFileOffset left.file.entry.openFileId
            left.file.openFile (left.file.openFile.offset + p.count.val),tail,[],failures jt.space later,cpu⟩) := by
      change ((do
        let some kernel := j.copyToUser left.file.buffer (readTransferBytes j p.regular p.count.val)
          | throw .copyFaultWithinWritablePrefix
        applyEffect (.returning (BitVec.ofNat 64 p.count.val)
          (kernel.setOpenFileOffset left.file.entry.openFileId left.file.openFile
            (left.file.openFile.offset + p.count.val)))) : SysM (BitVec 64)).run _ = _
      cases j.copyToUser left.file.buffer (readTransferBytes j p.regular p.count.val) <;> rfl
    have seff : (Read.effect s (.file right.file) (.transferred q)).run ⟨s,tail,[],failures st.space later,cpu⟩ =
        match s.copyToUser right.file.buffer (readTransferBytes s q.regular q.count.val) with
        | none => .error .copyFaultWithinWritablePrefix
        | some u => .ok (BitVec.ofNat 64 q.count.val,⟨u.setOpenFileOffset right.file.entry.openFileId
            right.file.openFile (right.file.openFile.offset + q.count.val),tail,[],failures st.space later,cpu⟩) := by
      change ((do
        let some kernel := s.copyToUser right.file.buffer (readTransferBytes s q.regular q.count.val)
          | throw .copyFaultWithinWritablePrefix
        applyEffect (.returning (BitVec.ofNat 64 q.count.val)
          (kernel.setOpenFileOffset right.file.entry.openFileId right.file.openFile
            (right.file.openFile.offset + q.count.val)))) : SysM (BitVec 64)).run _ = _
      cases s.copyToUser right.file.buffer (readTransferBytes s q.regular q.count.val) <;> rfl
    rw [jeff,seff,← equal]
    generalize j.copyToUser left.file.buffer (readTransferBytes j p.regular p.count.val) = jc at paired ⊢
    generalize s.copyToUser right.file.buffer (readTransferBytes s q.regular p.count.val) = sc at paired ⊢
    cases paired with
    | none => exact .refused _ _ faultQuiet
    | @some ju su ok =>
      obtain ⟨jshape,sshape,related,jcur,scur⟩ := ok
      exact .both _ _ _ _ later _ ⟨rfl,.transferred p.count.val,rfl,
        congrArg (fun u : KernelData => u.setOpenFileOffset _ _ _) jshape,
        congrArg (fun u : KernelData => u.setOpenFileOffset _ _ _) sshape,related,
        Nat.le_of_eq jcur.symm,Nat.le_of_eq scur.symm⟩
  case stoppedDuringTransfer.stoppedDuringTransfer p q =>
    have equal := ReadChoiceView.stopped.inj same
    have paired := store p.copied.val p.regular q.regular
    have jeff : (Read.effect j (.file left.file) (.stoppedDuringTransfer p)).run
          ⟨j,tail,[],failures jt.space later,cpu⟩ =
        match j.copyToUser left.file.buffer (readTransferBytes j p.regular p.copied.val) with
        | none => .error .copyFaultWithinWritablePrefix
        | some u => .ok ((ReadChoiceView.stopped p.copied.val).value,
            ⟨if p.copied.val = 0 then u else u.setOpenFileOffset left.file.entry.openFileId
              left.file.openFile (left.file.openFile.offset + p.copied.val),tail,[],failures jt.space later,cpu⟩) := by
      change ((do
        let some kernel := j.copyToUser left.file.buffer (readTransferBytes j p.regular p.copied.val)
          | throw .copyFaultWithinWritablePrefix
        if p.copied.val = 0 then applyEffect (.returning Errno.EFAULT.result kernel)
        else applyEffect (.returning (BitVec.ofNat 64 p.copied.val)
          (kernel.setOpenFileOffset left.file.entry.openFileId left.file.openFile
            (left.file.openFile.offset + p.copied.val)))) : SysM (BitVec 64)).run _ = _
      cases j.copyToUser left.file.buffer (readTransferBytes j p.regular p.copied.val) with
      | none => rfl
      | some u => by_cases zero : p.copied.val = 0 <;> simp only [ReadChoiceView.value,zero,↓reduceIte] <;> rfl
    have seff : (Read.effect s (.file right.file) (.stoppedDuringTransfer q)).run
          ⟨s,tail,[],failures st.space later,cpu⟩ =
        match s.copyToUser right.file.buffer (readTransferBytes s q.regular q.copied.val) with
        | none => .error .copyFaultWithinWritablePrefix
        | some u => .ok ((ReadChoiceView.stopped q.copied.val).value,
            ⟨if q.copied.val = 0 then u else u.setOpenFileOffset right.file.entry.openFileId
              right.file.openFile (right.file.openFile.offset + q.copied.val),tail,[],failures st.space later,cpu⟩) := by
      change ((do
        let some kernel := s.copyToUser right.file.buffer (readTransferBytes s q.regular q.copied.val)
          | throw .copyFaultWithinWritablePrefix
        if q.copied.val = 0 then applyEffect (.returning Errno.EFAULT.result kernel)
        else applyEffect (.returning (BitVec.ofNat 64 q.copied.val)
          (kernel.setOpenFileOffset right.file.entry.openFileId right.file.openFile
            (right.file.openFile.offset + q.copied.val)))) : SysM (BitVec 64)).run _ = _
      cases s.copyToUser right.file.buffer (readTransferBytes s q.regular q.copied.val) with
      | none => rfl
      | some u => by_cases zero : q.copied.val = 0 <;> simp only [ReadChoiceView.value,zero,↓reduceIte] <;> rfl
    rw [jeff,seff,← equal]
    generalize j.copyToUser left.file.buffer (readTransferBytes j p.regular p.copied.val) = jc at paired ⊢
    generalize s.copyToUser right.file.buffer (readTransferBytes s q.regular p.copied.val) = sc at paired ⊢
    cases paired with
    | none => exact .refused _ _ faultQuiet
    | @some ju su ok =>
      obtain ⟨jshape,sshape,related,jcur,scur⟩ := ok
      refine .both _ _ _ _ later _ ⟨rfl,.stopped p.copied.val,rfl,?_,?_,?_,?_,?_⟩
      · by_cases zero : p.copied.val = 0
        · simp only [ReadChoiceView.after,zero,↓reduceIte]
          exact jshape
        · simp only [ReadChoiceView.after,zero,↓reduceIte]
          exact congrArg (fun u : KernelData => u.setOpenFileOffset _ _ _) jshape
      · by_cases zero : p.copied.val = 0
        · simp only [ReadChoiceView.after,zero,↓reduceIte]
          exact sshape
        · simp only [ReadChoiceView.after,zero,↓reduceIte]
          exact congrArg (fun u : KernelData => u.setOpenFileOffset _ _ _) sshape
      · by_cases zero : p.copied.val = 0 <;> simp only [zero,↓reduceIte] <;> exact related
      · by_cases zero : p.copied.val = 0 <;> simp only [zero,↓reduceIte] <;> exact Nat.le_of_eq jcur.symm
      · by_cases zero : p.copied.val = 0 <;> simp only [zero,↓reduceIte] <;> exact Nat.le_of_eq scur.symm

/-! ## The reply -/

private theorem mappedOfPtes {sp : AddressSpace} {store : BackingStore} (h : PtesAllocated sp store) :
    MappedPagesAllocated sp store := by
  intro v m id hit page
  simp only [AddressSpace.mapping?,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq] at hit
  obtain ⟨pte,row,⟨⟨off,region⟩,_,rfl⟩⟩ := hit
  exact decide_eq_true (h v pte id row page)

/-- The descriptor reader on a kernel that differs in its address spaces and backing store. -/
private def readerAfter {k : KernelData} {raw : RawArguments} (r : VectorReadDescriptor k raw)
    (spaces backing) (sp : AddressSpace)
    (atSpace : ({k with spaces,backing} : KernelData).currentSpace? = some sp) :
    VectorReadDescriptor {k with spaces,backing} raw where
  table := r.table
  space := sp
  desc := ⟨r.desc.descriptor,r.desc.entry,r.desc.openFile,r.desc.descriptorPresent,r.desc.openFilePresent⟩
  file := r.file
  selectedTable := r.selectedTable
  selectedSpace := atSpace
  number := r.number
  target := r.target
  read := r.read

/-- The read site of a descriptor reader over a known regular file. `regularReadSiteOf` without
the access of the window. -/
def fileReadAtOf {k : KernelData} {raw : RawArguments} (reader : VectorReadDescriptor k raw)
    (metadata : FileMetadata) (present : k.fileSystem.metadata.get? reader.file = some metadata)
    (regular : metadata.kind = .regular) (size : Nat) (pages : Std.TreeMap Nat BackingStore.PageId compare)
    (contents : k.fileSystem.contents.get? reader.file = some (.known size pages))
    (range : TransferRangeValid reader.desc.openFile.offset raw.arg3.toNat)
    (userRange : AddressSpace.isUserRange raw.arg2.toNat raw.arg3.toNat = true)
    (notDevtmpfs : reachesDevtmpfsFile metadata = false) (tmpfs : metadata.fileSystemType = some .tmpfs)
    (regions : FileRegionsOnly reader.space) :
    FileReadAt k raw where
  table := reader.table
  file := readFileOf reader metadata present range
  regular := ⟨size,pages,regular,contents,_,rfl⟩
  tableFound := reader.selectedTable
  spaceFound := reader.selectedSpace
  descriptor := reader.number
  buffer := rfl
  request := rfl
  userRange := userRange
  notDevtmpfs := notDevtmpfs
  direct := ProvableZdr.Gate.LinuxLemmas.directGuard_of_tmpfs _ tmpfs
  separate := separateOfRegions regions _

/-- The open descriptions agree after both machines move the offset of the descriptor they read.
`readOffsetAgree` at any pair of kernels. -/
private theorem offsetAgreeAt {tid : Tid} {j s : KernelData} {jt st : Task} {raw : RawArguments}
    (files : OpenAgree tid j s) (jcur : j.current = some tid) (scur : s.current = some tid)
    (jfound : j.task? tid = some jt) (sfound : s.task? tid = some st)
    (jrows : ChildFdRows tid j) (srows : ChildFdRows tid s)
    (left : FileReadAt j raw) (right : FileReadAt s raw)
    (free : left.file.descriptor ≠ 1 ∧ left.file.descriptor ≠ 2) (jb sb : BackingStore) (n : Nat) :
    OpenAgree tid
      (({j with backing := jb} : KernelData).setOpenFileOffset left.file.entry.openFileId left.file.openFile
        (left.file.openFile.offset + n))
      (({s with backing := sb} : KernelData).setOpenFileOffset right.file.entry.openFileId right.file.openFile
        (right.file.openFile.offset + n)) := by
  have jtab : j.fileTable? jt.fileTable = some left.table := by
    simpa only [KernelData.currentFileTable?,KernelData.currentTask?,jcur,jfound,Option.bind_some] using left.tableFound
  have stab : s.fileTable? st.fileTable = some right.table := by
    simpa only [KernelData.currentFileTable?,KernelData.currentTask?,scur,sfound,Option.bind_some] using right.tableFound
  have jalias : EngineFdAliases left.table := by
    obtain ⟨other,tab,found,atTab,aliases⟩ := jrows
    cases Option.some.inj (jfound.symm.trans found)
    cases Option.some.inj (atTab.symm.trans jtab)
    exact aliases
  have salias : EngineFdAliases right.table := by
    obtain ⟨other,tab,found,atTab,aliases⟩ := srows
    cases Option.some.inj (sfound.symm.trans found)
    cases Option.some.inj (atTab.symm.trans stab)
    exact aliases
  have same := left.descriptor.trans right.descriptor.symm
  have leftSlot : left.table.descriptors[left.file.descriptor]? = some left.file.entry := left.file.descriptorPresent
  have rightSlot : right.table.descriptors[left.file.descriptor]? = some right.file.entry :=
    same ▸ right.file.descriptorPresent
  have off := files.agree jfound sfound jtab stab leftSlot rightSlot left.file.openFilePresent
    right.file.openFilePresent
  constructor
  intro x y ta tb idx ent file rowA rowB tabA tabB slot opened
  cases Option.some.inj (jfound.symm.trans rowA)
  cases Option.some.inj (sfound.symm.trans rowB)
  cases Option.some.inj (jtab.symm.trans tabA)
  cases Option.some.inj (stab.symm.trans tabB)
  by_cases equal : left.file.descriptor = idx
  · subst idx
    cases Option.some.inj (rightSlot.symm.trans slot)
    simp only [KernelData.setOpenFileOffset,OpenFileTable.insert,Std.TreeMap.get?_eq_getElem?,
      Std.TreeMap.getElem?_insert_self,Option.some.injEq] at opened
    subst file
    exact ⟨_,{left.file.openFile with offset := left.file.openFile.offset + n},leftSlot,
      by simp [KernelData.setOpenFileOffset,OpenFileTable.insert],congrArg (· + n) off.1,off.2⟩
  · have disjoint {tab : FileTable} {x y : DescriptorEntry} (aliases : EngineFdAliases tab)
        (xslot : tab.descriptors[left.file.descriptor]? = some x) (yslot : tab.descriptors[idx]? = some y) :
        x.openFileId ≠ y.openFileId := by
      intro eq
      rcases aliases xslot yslot eq with h | ⟨h,_⟩ | ⟨h,_⟩
      · exact equal h
      · exact free.1 h
      · exact free.2 h
    have ds := disjoint salias rightSlot slot
    have old : s.openFiles.openFiles.get? ent.openFileId = some file := by
      simpa [KernelData.setOpenFileOffset,OpenFileTable.insert,Std.TreeMap.getElem?_insert,ds] using opened
    obtain ⟨je,jf,atJ,openedJ,fields⟩ := files.fromSolo jfound sfound jtab stab slot old
    have dj := disjoint jalias leftSlot atJ
    exact ⟨je,jf,atJ,by simpa [KernelData.setOpenFileOffset,OpenFileTable.insert,Std.TreeMap.getElem?_insert,dj] using openedJ,fields⟩

private theorem choiceAgreeAt {tid : Tid} {j s : KernelData} {jt st : Task} {raw : RawArguments}
    (files : OpenAgree tid j s) (jcur : j.current = some tid) (scur : s.current = some tid)
    (jfound : j.task? tid = some jt) (sfound : s.task? tid = some st)
    (jrows : ChildFdRows tid j) (srows : ChildFdRows tid s)
    (left : FileReadAt j raw) (right : FileReadAt s raw)
    (free : left.file.descriptor ≠ 1 ∧ left.file.descriptor ≠ 2) (jb sb : BackingStore) (c : ReadChoiceView) :
    OpenAgree tid (c.after left.file jb) (c.after right.file sb) := by
  cases c with
  | failed => exact files
  | transferred n => exact offsetAgreeAt files jcur scur jfound sfound jrows srows left right free jb sb n
  | stopped n =>
    by_cases zero : n = 0
    · simp only [ReadChoiceView.after,zero,ite_true]
      exact files.transport (fun t ht => ⟨t,ht,rfl⟩) (fun t ht => ⟨t,ht,rfl⟩)
        (fun _ => rfl) (fun _ => rfl) (fun _ f h => ⟨f,h,rfl,rfl⟩) (fun _ f h => ⟨f,h,rfl,rfl⟩)
    · simp only [ReadChoiceView.after,zero,ite_false]
      exact offsetAgreeAt files jcur scur jfound sfound jrows srows left right free jb sb n

/-- **The reply of a `read` of a regular file**, through every growth and restart. The file holds
the same bytes on both machines and its pages lie below both allocation cursors. No access fact
of either machine is an input. Neither machine's pipes change. -/
theorem fileReadGrowing {b0 req weights} {run : ChildRun} {loaded past j s jt st e answers finish events}
    (launch : runqLaunch gateElf b0 req weights run loaded) (ready : Sub.GenModel.EngineUserReady)
    (safe : Llama2c.PrefixSafe loaded run.tid soloPorts) (hist : AdmittedEdges loaded past s)
    (live : ∀ edge ∈ past, Ladder.exitStatus? edge.events = none)
    (site : ChildSyscallSite run j s jt st e)
    (nr : (Engine.syscallNumber e.context).toNat = Llama2c.SYS_read)
    (jl : VectorReadDescriptor j.external (Engine.syscallArguments e.context))
    (sl : VectorReadDescriptor s.external (Engine.syscallArguments e.context)) {bytes : List UInt8}
    (jh : RegularFileHolds j.external jl.file bytes) (sh : RegularFileHolds s.external sl.file bytes)
    (jlow : InodeAllocated j.external jl.file) (slow : InodeAllocated s.external sl.file)
    (range : AddressSpace.isUserRange (Engine.syscallArguments e.context).arg2.toNat
      (Engine.syscallArguments e.context).arg3.toNat = true)
    (valid : TransferRangeValid jl.desc.openFile.offset (Engine.syscallArguments e.context).arg3.toNat)
    (actual : Engine.step P j (.reply answers) = .next finish events) :
    ∃ next, Engine.step P s (.reply answers) = .next next events ∧
      SameChildStep run.tid run.sink soloPorts.sink ⟨j,.reply answers,finish,events⟩
        ⟨s,.reply answers,next,events⟩ ∧
      runSem run (engineSocketView finish) next ∧
      finish.external.pipes = j.external.pipes ∧ next.external.pipes = s.external.pipes := by
  have mask : e.context.get .rax &&& 0xffffffff = Read.number :=
    (maskedSyscallNumber e).trans (BitVec.eq_of_toNat_eq nr)
  have free : jl.desc.descriptor ≠ 1 ∧ jl.desc.descriptor ≠ 2 := by
    have args := site.call.args
    rw [nr] at args
    change Llama2c.fdIn _ [0,3,4] = true at args
    simp [Llama2c.fdIn] at args
    rw [jl.number]
    rcases args with h | h | h <;> simp [h]
  have offsets := readOffsetsAgree site jl sl
  have svalid : TransferRangeValid sl.desc.openFile.offset (Engine.syscallArguments e.context).arg3.toNat := by
    rw [← offsets]; exact valid
  let Q : KernelData → KernelData → Prop := fun kj ks =>
    kj.pipes = j.external.pipes ∧ ks.pipes = s.external.pipes
  suffices one : ∀ kj ks ans, RoundSite run j.external s.external kj ks →
      FileRound st.space j.external s.external kj ks →
      Step jt.space st.space (Engine.cpuInfo P)
        (fun x y kj' ks' => x = y ∧ RoundPost run e j.external s.external x kj' ks' ∧
          ∀ v, x = .returns v → Q kj' ks')
        ((Read.execute (Read.Arguments.decode (Engine.syscallArguments e.context))).run
          ⟨kj,ans,[],failures jt.space [],Engine.cpuInfo P⟩)
        ((Read.execute (Read.Arguments.decode (Engine.syscallArguments e.context))).run
          ⟨ks,ans,[],failures st.space [],Engine.cpuInfo P⟩) by
    obtain ⟨next,step,same,sem,kj,ks,⟨jtasks,jeq⟩,⟨stasks,seq⟩,jp,sp⟩ :=
      growRetryReplyInv (FileRound st.space j.external s.external) Q launch ready safe hist live site
        (Read.execute (Read.Arguments.decode (Engine.syscallArguments e.context)))
        (fun k ans => by rw [mask]; rfl) (FileRound.start safe site hist live)
        (fun kj ks first count m n _ inv _ top => inv.grow first count top) one actual
    exact ⟨next,step,same,sem,by rw [jeq]; exact jp,by rw [seq]; exact sp⟩
  intro kj ks ans mem round
  obtain ⟨ext,files,⟨jsp,jbk,rfl⟩,⟨ssp,sbk,rfl⟩⟩ := mem
  let kj : KernelData := {j.external with spaces := jsp,backing := jbk}
  let ks : KernelData := {s.external with spaces := ssp,backing := sbk}
  obtain ⟨x,y,rho,js,ss,rel⟩ := ext.pages
  have jtask : kj.currentTask? = some jt := by
    change j.external.currentTask? = _; simp [KernelData.currentTask?,site.joint.current,site.joint.found]
  have stask : ks.currentTask? = some st := by
    change s.external.currentTask? = _; simp [KernelData.currentTask?,site.solo.current,site.solo.found]
  have js : kj.currentSpace? = some x := js
  have ss : ks.currentSpace? = some y := ss
  have jspace : kj.space? jt.space = some x := by
    simpa only [KernelData.currentSpace?,jtask,Option.bind_some] using js
  have sspace : ks.space? st.space = some y := by
    simpa only [KernelData.currentSpace?,stask,Option.bind_some] using ss
  obtain ⟨readOnly,jalloc,salloc,limits⟩ := ext.extra.repair.selected jt st x y site.joint.found site.solo.found
    jspace sspace
  have lj : NoKvm kj := ⟨site.joint.kvm.files,site.joint.kvm.vms⟩
  have ls : NoKvm ks := ⟨site.solo.kvm.files,site.solo.kvm.vms⟩
  have frame : CopyFrame rho x y kj ks jt st := ⟨mappedOfPtes jalloc,mappedOfPtes salloc,jtask,stask,jspace,sspace,
    readOnly,limits,ext.extra.repair.minimum,ext.extra.repair.guardGap⟩
  have pages : ChildSpace rho x y kj.backing ks.backing := rel
  have jheld : RegularFileHolds kj jl.file bytes := holdsKept jh jlow rfl round.jbytes
  have sheld : RegularFileHolds ks sl.file bytes := holdsKept sh slow rfl round.sbytes
  obtain ⟨jmd,jpages,jpresent,jregular,jtmpfs,jcontents,jread⟩ := jheld
  obtain ⟨smd,spages,spresent,sregular,stmpfs,scontents,sread⟩ := sheld
  have sregions : FileRegionsOnly y := round.regions y sspace
  have jregions : FileRegionsOnly x := by
    intro key r entry p file
    rw [rel.regions] at entry
    exact sregions key r entry p file
  let left : FileReadAt kj (Engine.syscallArguments e.context) :=
    fileReadAtOf (readerAfter jl jsp jbk x js) jmd jpresent jregular _ _ jcontents valid range
      (tmpfs_not_devtmpfs jtmpfs) jtmpfs jregions
  let right : FileReadAt ks (Engine.syscallArguments e.context) :=
    fileReadAtOf (readerAfter sl ssp sbk y ss) smd spresent sregular _ _ scontents svalid range
      (tmpfs_not_devtmpfs stmpfs) stmpfs sregions
  have attempt := fileRead_step (cpu := Engine.cpuInfo P) frame pages left right rfl offsets
    (jread.trans sread.symm) ans []
  apply WriteCopy.Step.mapPost attempt
  rintro out _ u v ⟨rfl,c,rfl,jshape,sshape,related,jc,sc⟩
  have jf := c.after_facts left.file u.backing lj
  have sf := c.after_facts right.file v.backing ls
  rw [← jshape] at jf
  rw [← sshape] at sf
  have agree := choiceAgreeAt files site.joint.current site.solo.current site.joint.found site.solo.found
    ext.extra.jointFds ext.extra.soloFds left right free u.backing v.backing c
  rw [← jshape,← sshape] at agree
  have ext' : ChildExternal run.tid run.sink soloPorts.sink (LiveFiles run.tid 7) u v := by
    obtain ⟨fj,hj⟩ := ReadChoiceView.after_shape jshape
    obtain ⟨fs,hs⟩ := ReadChoiceView.after_shape sshape
    rw [hj,hs]
    exact liveExternal_backing ext js ss jc sc related
  exact ⟨rfl,.returned _ u v ext' agree jf.1 jf.2.1 sf.1 sf.2.1 jf.2.2.2 sf.2.2.2,
    fun _ _ => ⟨jf.2.2.1,sf.2.2.1⟩⟩

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
