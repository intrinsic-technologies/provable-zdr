import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.GrowFile
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.ReadvFileSite
import LinuxUserProofs.VM.Readv

/-! # A regular-file `readv`, paired through every stack growth

A `readv` of the model or the tokenizer imports its array, checks the windows it may copy, reads
its choice from the answers, and scatters the file's bytes (`Readv.executeFile`). Each slot of the
array and each window is checked against user memory. A check that reaches the stack growth
window restarts the call on both machines after the same growth (`growRetryReplyInv`).

`fileVector_step` pairs one attempt, with no access fact of either machine:

* the import by `WriteCopy.import_step`;
* the windows by `checkIovecs_step`, one `checkUserAccess` at a time;
* the choice and the scatter by the page relation (`paired_readv_choice`,
  `VectorReadPair.scatter`).

`fileReadvGrowing` is the reply. The attempts keep the file regions and the file bytes as those
of `read` do (`FileRound`, `Src.GrowFile`). -/

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserPrelude LinuxUser.Syscalls LinuxUser.Syscalls.Files
open LinuxUserProofs LinuxUserProofs.EngineProjection LinuxUserProofs.VM
open WriteCopy (Step failures)

/-! ## The pieces of one attempt -/

/-- The check of the windows of a vector transfer, paired: each window by the page relation. -/
theorem checkIovecs_step {rho a b} {j s : KernelData} {jt st : Task} {cpu : CpuInfo}
    (frame : CopyFrame rho a b j s jt st) (pages : ChildSpace rho a b j.backing s.backing)
    (access : AddressSpace.Access) (buffers : List Iovec) (count : Nat) (answers : List Answer)
    («ends» : List Nat) :
    Step jt.space st.space cpu (fun _ _ kj ks => kj = j ∧ ks = s)
      ((checkIovecsAccess access buffers count).run ⟨j,answers,[],failures jt.space «ends»,cpu⟩)
      ((checkIovecsAccess access buffers count).run ⟨s,answers,[],failures st.space «ends»,cpu⟩) := by
  induction buffers generalizing count answers «ends» with
  | nil => exact .both () () _ _ «ends» _ ⟨rfl,rfl⟩
  | cons buffer rest ih =>
    cases count with
    | zero => exact .both () () _ _ «ends» _ ⟨rfl,rfl⟩
    | succ count =>
      simp only [checkIovecsAccess]
      apply WriteCopy.Step.bind (WriteCopy.checkUserAccess_at pages frame.jspace frame.sspace frame.jtask
        frame.stask frame.ja frame.sa frame.limits frame.minimum frame.gap access _ _ answers «ends» cpu)
      rintro ⟨⟩ ⟨⟩ kj ks now tail ⟨hj,hs⟩
      rw [hj,hs]
      exact ih _ tail now

/-- A paired step under a map of its two results. -/
theorem stepMap {α β γ δ : Type} {ji si : AddressSpaceId} {cpu : CpuInfo}
    {Q : α → β → KernelData → KernelData → Prop} {l : Except Stop (α × Context)}
    {r : Except Stop (β × Context)} (f : α → γ) (g : β → δ) (h : Step ji si cpu Q l r) :
    Step ji si cpu (fun x y kj ks => ∃ u v, x = f u ∧ y = g v ∧ Q u v kj ks)
      ((fun p : α × Context => (f p.1,p.2)) <$> l) ((fun p : β × Context => (g p.1,p.2)) <$> r) := by
  cases h with
  | refused stop other quiet => exact .refused _ _ quiet
  | soloFileEnd other => exact .soloFileEnd _
  | grows start count remaining => exact .grows _ _ _
  | both x y kj ks «ends» rest ok => exact .both _ _ _ _ «ends» _ ⟨x,y,rfl,rfl,ok⟩

/-- A vector read into a space whose file regions are private does not follow the file's own
pages. `separateOfRegions` for `readv`. -/
theorem vectorSeparateOfRegions {k : KernelData} {ctx : ReadIovecTransferContext}
    (regions : FileRegionsOnly ctx.space) (regular : ReadIovecRegularContext k ctx) :
    regular.destinationFollowsSource = false := by
  apply Bool.eq_false_iff.mpr
  intro hazard
  obtain ⟨buffer,_,inner⟩ := List.any_eq_true.mp hazard
  obtain ⟨pair,mem,hit⟩ := List.any_eq_true.mp inner
  cases kind : pair.2.kind <;> simp only [kind] at hit <;> try contradiction
  exact (privconst% ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.ReadFileSite
    ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.noSharedMapping) regions mem _ _ kind

/-- One machine's regular-file `readv` after its import, before the access check of its windows.
`VectorReadSite.Ready` without its `access`. -/
structure VectorAt {k : KernelData} (site : VectorReadSite k) (raw : RawArguments) : Prop where
  table : k.currentFileTable? = some site.table
  descriptor : site.file.descriptor = (raw.arg1.setWidth 32).toNat
  notDevtmpfs : reachesDevtmpfsFile site.file.metadata = false
  /-- The direct-I/O guard (lean-x86), as `VectorReadSite.Ready.direct`. -/
  direct : (site.file.openFile.hasFlag OpenFlags.O_DIRECT &&
    !(implementationOf site.file.metadata).any (·.buffersDirectIo)) = false
  separate : site.regular.destinationFollowsSource = false

/-- `readv` of a regular file after its import is the check of its windows, then its transfer. A
copy of `VectorReadSite.dispatch` that keeps the check. -/
private theorem vectorChecked {k : KernelData} {raw : RawArguments} (site : VectorReadSite k)
    (ready : VectorAt site raw) {answers rest : List Answer} {cpu : CpuInfo}
    {growths after : Option (List (AddressSpaceId × Nat))}
    (imported : (importUserIovecs raw.arg2 (raw.arg3.setWidth 32).toNat).run ⟨k,answers,[],growths,cpu⟩ =
      .ok (.imported site.file.iovecs,⟨k,rest,[],after,cpu⟩)) :
    (Readv.execute (Readv.Arguments.decode raw)).run ⟨k,answers,[],growths,cpu⟩ =
      (Outcome.returns <$> (site.regular.checkDestination >>= fun _ => site.transfer)).run
        ⟨k,rest,[],after,cpu⟩ := by
  let reader : VectorReadDescriptor k raw :=
    ⟨site.table,site.file.space,site.file.toDescriptorContext,site.file.file,
      ready.table,site.selected,ready.descriptor,site.file.targetIsFile,site.file.readable⟩
  have readable : site.file.openFile.readable? = some ⟨site.file.readable⟩ := by
    simp [OpenFile.readable?,site.file.readable]
  rw [reader.route,StateT.run_map,StateT.run_map]
  apply congrArg
  dsimp only [reader]
  have kind : site.file.metadata.kind = .regular := site.regular.regular
  have notNode : site.file.metadata.kind.specialDevice?.isSome = false := by rw [kind]; rfl
  have file : fileContext? k site.file.toDescriptorContext = some site.file.toFileContext := fileContext_selected _
  have range : transferRange? site.file.openFile.offset site.file.iovecs.request = some ⟨site.file.rangeValid⟩ := by
    simp [transferRange?, site.file.rangeValid]
  have okBind {α β : Type} (v : α) (b : α → Except Stop β) : (Except.ok v >>= b) = b v := rfl
  simp only [Readv.executeFile,StateT.run_bind,imported,okBind,pure_bind,file,
    gapOnDeviceNodeOrDevtmpfsFile,notNode,ready.notDevtmpfs,Bool.false_eq_true,↓reduceIte,readable,range,
    ProvableZdr.Gate.LinuxLemmas.gapOnDirectTransfer_pass "readv" site.file.toFileContext ready.direct,StateT.run_pure]
  have eqFile : ({ toFileContext := site.file.toFileContext
                   space := site.file.space
                   iovecs := site.file.iovecs
                   readable := site.file.readable
                   rangeValid := site.file.rangeValid } : Readv.Context k site.table) = site.file := rfl
  rw [eqFile]
  simp only [kind,reduceBEq,Bool.false_eq_true,↓reduceIte,
    (privconst% ProvableZdr.Gate.TraceProofs.RegularReadvDispatch LinuxUserProofs.EngineProjection.selected_regular) site.regular,
    Option.any_some,ready.separate]
  rfl

/-- `VectorReadDescriptor.early`, for an import that changed the list of failed growths. -/
private theorem earlyRun {k : KernelData} {raw : RawArguments} (site : VectorReadDescriptor k raw)
    {answers rest : List Answer} {growths after : Option (List (AddressSpaceId × Nat))} {cpu : CpuInfo}
    {result : IovecImport} {value : BitVec 64}
    (parsed : (importUserIovecs raw.arg2 (raw.arg3.setWidth 32).toNat).run ⟨k,answers,[],growths,cpu⟩ =
      .ok (result,⟨k,rest,[],after,cpu⟩))
    (early : iovecReturn result = some value) :
    (Readv.execute (Readv.Arguments.decode raw)).run ⟨k,answers,[],growths,cpu⟩ =
      .ok (.returns value,⟨k,rest,[],after,cpu⟩) := by
  rw [site.route,StateT.run_map]
  simp only [Readv.executeFile,StateT.run_bind,parsed]
  cases result with
  | failed error => cases early; rfl
  | empty => cases early; rfl
  | imported => contradiction

/-- `rangeEarly`, for an import that changed the list of failed growths. -/
private theorem rangeRun {k : KernelData} {raw : RawArguments} (reader : VectorReadDescriptor k raw)
    {metadata : FileMetadata} (present : k.fileSystem.metadata.get? reader.file = some metadata)
    (regular : metadata.kind = .regular) (notDevtmpfs : reachesDevtmpfsFile metadata = false)
    {answers rest : List Answer} {growths after : Option (List (AddressSpaceId × Nat))} {cpu : CpuInfo}
    {iovecs : ImportedIovecs}
    (parsed : (importUserIovecs raw.arg2 (raw.arg3.setWidth 32).toNat).run ⟨k,answers,[],growths,cpu⟩ =
      .ok (.imported iovecs,⟨k,rest,[],after,cpu⟩))
    (invalid : ¬TransferRangeValid reader.desc.openFile.offset iovecs.request) :
    (Readv.execute (Readv.Arguments.decode raw)).run ⟨k,answers,[],growths,cpu⟩ =
      .ok (.returns Errno.EINVAL.result,⟨k,rest,[],after,cpu⟩) := by
  have file : fileContext? k reader.desc = some (FileContext.mk reader.desc reader.file metadata reader.target present) :=
    fileContext_selected (FileContext.mk reader.desc reader.file metadata reader.target present)
  have notNode : metadata.kind.specialDevice?.isSome = false := by rw [regular]; rfl
  have readable : reader.desc.openFile.readable? = some ⟨reader.read⟩ := by simp [OpenFile.readable?,reader.read]
  have range : transferRange? reader.desc.openFile.offset iovecs.request = none := by simp [transferRange?,invalid]
  have okBind {α β : Type} (v : α) (b : α → Except Stop β) : (Except.ok v >>= b) = b v := rfl
  rw [reader.route,StateT.run_map]
  simp only [Readv.executeFile,StateT.run_bind,parsed,okBind,pure_bind,file,
    gapOnDeviceNodeOrDevtmpfsFile,notNode,notDevtmpfs,Bool.false_eq_true,↓reduceIte,readable,range]
  rfl

private theorem vectorPacketCases {j s : Syscalls.Context} {jt st : FileTable}
    {a : Readv.Context j.kernel jt} {b : Readv.Context s.kernel st}
    {l : Except Stop (Readv.Choice j.kernel a × Syscalls.Context)}
    {r : Except Stop (Readv.Choice s.kernel b × Syscalls.Context)}
    (pair : ReadvPacketPair j s a b l r) :
    (∃ stop, l = .error stop ∧ r = .error stop) ∨
      ∃ x y rest, viewReadvChoice x = viewReadvChoice y ∧ l = .ok (x,{j with answers := rest}) ∧
        r = .ok (y,{s with answers := rest}) := by
  cases pair with
  | refused stop => exact .inl ⟨stop,rfl,rfl⟩
  | parsed same => exact .inr ⟨_,_,_,same,rfl,rfl⟩

/-- A paired parse of the vector read's choice is a paired step that keeps both kernels. -/
private theorem vectorStepOfPacket {ji si : AddressSpaceId} {cpu : CpuInfo} {kj ks : KernelData}
    {jtab stab : FileTable} {a : Readv.Context kj jtab} {b : Readv.Context ks stab}
    {rest : List Answer} {now : List Nat}
    {l : Except Stop (Readv.Choice kj a × Syscalls.Context)}
    {r : Except Stop (Readv.Choice ks b × Syscalls.Context)}
    (pair : ReadvPacketPair ⟨kj,rest,[],failures ji now,cpu⟩ ⟨ks,rest,[],failures si now,cpu⟩ a b l r)
    (quiet : ∀ stop, l = .error stop → ∀ w x y z, stop ≠ .input (.grewStack w x y z)) :
    Step ji si cpu (fun x y u v => viewReadvChoice x = viewReadvChoice y ∧ u = kj ∧ v = ks) l r := by
  rcases vectorPacketCases pair with ⟨stop,rfl,rfl⟩ | ⟨x,y,after,same,rfl,rfl⟩
  · exact .refused _ _ (quiet stop rfl)
  · exact .both _ _ _ _ now _ ⟨same,rfl,rfl⟩

private theorem faultQuiet (a b c d : Nat) :
    Stop.copyFaultWithinWritablePrefix ≠ .input (.grewStack a b c d) := by
  unfold Stop.copyFaultWithinWritablePrefix
  nofun

/-! ## One attempt -/

/-- The kernels after a paired regular-file `readv`: unchanged; or renamed backing stores, with
the offset of the descriptor moved by the same count on both machines when bytes were copied. -/
inductive ReadvAfter (rho : PageRenaming) (a b : AddressSpace) {j s : KernelData} {raw : RawArguments}
    (jl : VectorReadDescriptor j raw) (sl : VectorReadDescriptor s raw) :
    BitVec 64 → KernelData → KernelData → Prop where
  | kept (v : BitVec 64) : ReadvAfter rho a b jl sl v j s
  | copied (v : BitVec 64) (jb sb : BackingStore) (pages : ChildSpace rho a b jb sb)
      (jc : j.backing.nextPage ≤ jb.nextPage) (sc : s.backing.nextPage ≤ sb.nextPage) :
      ReadvAfter rho a b jl sl v {j with backing := jb} {s with backing := sb}
  | moved (v : BitVec 64) (jb sb : BackingStore) (n : Nat) (pages : ChildSpace rho a b jb sb)
      (jc : j.backing.nextPage ≤ jb.nextPage) (sc : s.backing.nextPage ≤ sb.nextPage) :
      ReadvAfter rho a b jl sl v
        (({j with backing := jb} : KernelData).setOpenFileOffset jl.desc.entry.openFileId jl.desc.openFile
          (jl.desc.openFile.offset + n))
        (({s with backing := sb} : KernelData).setOpenFileOffset sl.desc.entry.openFileId sl.desc.openFile
          (sl.desc.openFile.offset + n))

/-- **The transfer of a regular-file `readv` after its import, paired**: the check of the
windows, the choice, the scatter. -/
private theorem vectorTransfer_step {rho a b} {j s : KernelData} {jt st : Task} {cpu : CpuInfo}
    {raw : RawArguments} (frame : CopyFrame rho a b j s jt st) (pages : ChildSpace rho a b j.backing s.backing)
    (jl : VectorReadDescriptor j raw) (sl : VectorReadDescriptor s raw)
    (ja : jl.space = a) (sb : sl.space = b) {bytes : List UInt8}
    {jmd smd : FileMetadata} {jpages spages : Std.TreeMap Nat BackingStore.PageId compare}
    (jpresent : j.fileSystem.metadata.get? jl.file = some jmd) (jregular : jmd.kind = .regular)
    (jcontents : j.fileSystem.contents.get? jl.file = some (.known bytes.length jpages))
    (jread : FileContents.read (.known bytes.length jpages) j.backing 0 bytes.length = some bytes)
    (spresent : s.fileSystem.metadata.get? sl.file = some smd) (sregular : smd.kind = .regular)
    (scontents : s.fileSystem.contents.get? sl.file = some (.known bytes.length spages))
    (sread : FileContents.read (.known bytes.length spages) s.backing 0 bytes.length = some bytes)
    (offset : jl.desc.openFile.offset = sl.desc.openFile.offset) (iovecs : ImportedIovecs)
    (valid : TransferRangeValid jl.desc.openFile.offset iovecs.request)
    (svalid : TransferRangeValid sl.desc.openFile.offset iovecs.request)
    (answers : List Answer) («ends» : List Nat) :
    let l := vectorSiteOf jl jmd jpresent jregular _ _ jcontents iovecs valid
    let r := vectorSiteOf sl smd spresent sregular _ _ scontents iovecs svalid
    Step jt.space st.space cpu (fun x y kj ks => x = y ∧ ReadvAfter rho a b jl sl x kj ks)
      ((l.regular.checkDestination >>= fun _ => l.transfer).run ⟨j,answers,[],failures jt.space «ends»,cpu⟩)
      ((r.regular.checkDestination >>= fun _ => r.transfer).run ⟨s,answers,[],failures st.space «ends»,cpu⟩) := by
  intro l r
  have jfiles : PrivateFilesReadOnly a := by simpa only [PrivateFilesReadOnly,pages.regions] using frame.files
  have spaces : ChildSpace rho l.file.space r.file.space j.backing s.backing := by
    change ChildSpace rho jl.space sl.space _ _
    rw [ja,sb]
    exact pages
  have pair : VectorReadPair rho l r := by
    refine ⟨spaces,?_,?_,?_,rfl,offset,rfl,jread.trans sread.symm⟩
    · change MappedPagesAllocated jl.space _; rw [ja]; exact frame.ja
    · change MappedPagesAllocated sl.space _; rw [sb]; exact frame.sa
    · change PrivateFilesReadOnly sl.space; rw [sb]; exact frame.files
  have lfiles : PrivateFilesReadOnly l.file.space := by
    change PrivateFilesReadOnly jl.space; rw [ja]; exact jfiles
  have lspace : j.space? jt.space = some l.file.space := by
    change _ = some jl.space; rw [ja]; exact frame.jspace
  have rspace : s.space? st.space = some r.file.space := by
    change _ = some sl.space; rw [sb]; exact frame.sspace
  have window : r.regular.checkDestination = l.regular.checkDestination := by
    change checkIovecsAccess .write iovecs.buffers
        (transferBound iovecs.request (bytes.length - sl.desc.openFile.offset) iovecs.request) =
      checkIovecsAccess .write iovecs.buffers
        (transferBound iovecs.request (bytes.length - jl.desc.openFile.offset) iovecs.request)
    rw [offset]
  rw [window]
  apply WriteCopy.Step.bind (checkIovecs_step frame pages .write _ _ answers «ends»)
  rintro ⟨⟩ ⟨⟩ kj ks now rest ⟨hj,hs⟩
  rw [hj,hs]
  have choice : Step jt.space st.space cpu
      (fun x y kj ks => viewReadvChoice x = viewReadvChoice y ∧ kj = j ∧ ks = s)
      ((Readv.Choice.read j l.file (some l.regular)).run ⟨j,rest,[],failures jt.space now,cpu⟩)
      ((Readv.Choice.read s r.file (some r.regular)).run ⟨s,rest,[],failures st.space now,cpu⟩) := by
    have parsed := paired_readv_choice (j := ⟨j,rest,[],failures jt.space now,cpu⟩)
      (s := ⟨s,rest,[],failures st.space now,cpu⟩) (a := l.file) (b := r.file) l.regular r.regular rfl rfl
      offset rfl (regular_readv_bound spaces l.regular r.regular rfl rfl offset)
    refine vectorStepOfPacket parsed (fun stop bad => ?_)
    rcases readv_choice_answers (growths := failures jt.space now) (cpu := cpu) j l.file l.regular rest with
      ⟨err,kind,refused⟩ | ⟨_,_,good⟩
    · obtain rfl := Except.error.inj (bad.symm.trans refused)
      rcases kind with rfl | rfl <;> exact fun _ _ _ _ => nofun
    · rw [good] at bad
      cases bad
  change Step _ _ _ _
    ((Readv.Choice.read j l.file (some l.regular) >>= fun x => Readv.effect j l.file x).run _)
    ((Readv.Choice.read s r.file (some r.regular) >>= fun x => Readv.effect s r.file x).run _)
  apply WriteCopy.Step.bind choice
  rintro x y kj ks later tail ⟨same,hj,hs⟩
  rw [hj,hs,l.effect (ctx := ⟨j,tail,[],failures jt.space later,cpu⟩) x,
    r.effect (ctx := ⟨s,tail,[],failures st.space later,cpu⟩) y,← same]
  have paired := pair.scatter (viewReadvChoice x)
  generalize jsc : l.scatter (viewReadvChoice x) = u at paired ⊢
  generalize ssc : r.scatter (viewReadvChoice x) = v at paired ⊢
  cases paired with
  | none => exact .refused _ _ faultQuiet
  | @some jc sc ok =>
    obtain ⟨jshape,sshape,related⟩ := ok
    have related : ChildSpace rho a b jc.backing sc.backing := by
      have h : ChildSpace rho jl.space sl.space jc.backing sc.backing := related
      rw [ja,sb] at h
      exact h
    have jcur := (privconst% ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.ReadvFileReply
      ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.scatterChoiceCursor) l lfiles frame.jtask lspace _ jsc
    have rfiles : PrivateFilesReadOnly r.file.space := pair.privateFiles
    have scur := (privconst% ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.ReadvFileReply
      ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.scatterChoiceCursor) r rfiles frame.stask rspace _ ssc
    refine .both _ _ _ _ later _ ⟨rfl,?_⟩
    generalize viewReadvChoice x = c at jsc ssc ⊢
    cases c with
    | failed reason =>
      cases Option.some.inj jsc
      cases Option.some.inj ssc
      exact .kept _
    | transferred n =>
      have jmove : l.advance jc (.transferred n) = ({j with backing := jc.backing} : KernelData).setOpenFileOffset
          jl.desc.entry.openFileId jl.desc.openFile (jl.desc.openFile.offset + n) :=
        congrArg (fun u : KernelData => u.setOpenFileOffset _ _ _) jshape
      have smove : r.advance sc (.transferred n) = ({s with backing := sc.backing} : KernelData).setOpenFileOffset
          sl.desc.entry.openFileId sl.desc.openFile (sl.desc.openFile.offset + n) :=
        congrArg (fun u : KernelData => u.setOpenFileOffset _ _ _) sshape
      rw [jmove,smove]
      exact .moved _ _ _ n related jcur scur
    | stopped n =>
      by_cases zero : n = 0
      · have jstay : l.advance jc (.stopped n) = {j with backing := jc.backing} := by
          simp only [VectorReadSite.advance,zero,↓reduceIte]; exact jshape
        have sstay : r.advance sc (.stopped n) = {s with backing := sc.backing} := by
          simp only [VectorReadSite.advance,zero,↓reduceIte]; exact sshape
        rw [jstay,sstay]
        exact .copied _ _ _ related jcur scur
      · have jmove : l.advance jc (.stopped n) = ({j with backing := jc.backing} : KernelData).setOpenFileOffset
            jl.desc.entry.openFileId jl.desc.openFile (jl.desc.openFile.offset + n) := by
          simp only [VectorReadSite.advance,zero,↓reduceIte]
          exact congrArg (fun u : KernelData => u.setOpenFileOffset _ _ _) jshape
        have smove : r.advance sc (.stopped n) = ({s with backing := sc.backing} : KernelData).setOpenFileOffset
            sl.desc.entry.openFileId sl.desc.openFile (sl.desc.openFile.offset + n) := by
          simp only [VectorReadSite.advance,zero,↓reduceIte]
          exact congrArg (fun u : KernelData => u.setOpenFileOffset _ _ _) sshape
        rw [jmove,smove]
        exact .moved _ _ _ n related jcur scur

/-- **One attempt of a regular-file `readv`, paired.** The import of the array and the check of
each window are paired by the page relation, and a growth restarts the call on both machines.
Both machines parse the same choice, and scatter the same bytes through renamed pages. -/
theorem fileVector_step {rho a b} {j s : KernelData} {jt st : Task} {cpu : CpuInfo} {raw : RawArguments}
    (frame : CopyFrame rho a b j s jt st) (pages : ChildSpace rho a b j.backing s.backing)
    (src : PipePass.SourcePair j s) (check : WriteCopy.Checks j s jt.space st.space cpu)
    (jl : VectorReadDescriptor j raw) (sl : VectorReadDescriptor s raw) {bytes : List UInt8}
    (jh : RegularFileHolds j jl.file bytes) (sh : RegularFileHolds s sl.file bytes)
    (regions : FileRegionsOnly b)
    (offset : jl.desc.openFile.offset = sl.desc.openFile.offset)
    (small : (raw.arg3.setWidth 32).toNat ≤ fastIovCount) (answers : List Answer) («ends» : List Nat) :
    Step jt.space st.space cpu
      (fun x y kj ks => x = y ∧ ∃ v, x = .returns v ∧ ReadvAfter rho a b jl sl v kj ks)
      ((Readv.execute (Readv.Arguments.decode raw)).run ⟨j,answers,[],failures jt.space «ends»,cpu⟩)
      ((Readv.execute (Readv.Arguments.decode raw)).run ⟨s,answers,[],failures st.space «ends»,cpu⟩) := by
  have jsel : j.currentSpace? = some a := by
    simp only [KernelData.currentSpace?,frame.jtask,Option.bind_some,frame.jspace]
  have ssel : s.currentSpace? = some b := by
    simp only [KernelData.currentSpace?,frame.stask,Option.bind_some,frame.sspace]
  have ja : jl.space = a := Option.some.inj (jl.selectedSpace.symm.trans jsel)
  have sb : sl.space = b := Option.some.inj (sl.selectedSpace.symm.trans ssel)
  obtain ⟨jmd,jpages,jpresent,jregular,jtmpfs,jcontents,jread⟩ := jh
  obtain ⟨smd,spages,spresent,sregular,stmpfs,scontents,sread⟩ := sh
  have first := WriteCopy.import_step src check raw.arg2 (raw.arg3.setWidth 32).toNat small answers «ends»
  generalize jrun : (importUserIovecs raw.arg2 (raw.arg3.setWidth 32).toNat).run
    ⟨j,answers,[],failures jt.space «ends»,cpu⟩ = left at first
  generalize srun : (importUserIovecs raw.arg2 (raw.arg3.setWidth 32).toNat).run
    ⟨s,answers,[],failures st.space «ends»,cpu⟩ = right at first
  cases first with
  | refused stop other quiet =>
    rw [jl.refuse jrun]
    exact .refused _ _ quiet
  | soloFileEnd other =>
    rw [sl.refuse srun]
    exact .soloFileEnd _
  | grows start count remaining =>
    rw [jl.refuse jrun,sl.refuse srun]
    exact .grows _ _ _
  | both x y kj ks now rest ok =>
    obtain ⟨same,hj,hs⟩ := ok
    rw [hj] at jrun
    rw [hs,← same] at srun
    cases early : iovecReturn x with
    | some value =>
      rw [earlyRun jl jrun early,earlyRun sl srun early]
      exact .both _ _ _ _ now _ ⟨rfl,_,rfl,.kept value⟩
    | none =>
      cases x with
      | failed error => simp [iovecReturn] at early
      | empty => simp [iovecReturn] at early
      | imported iovecs =>
        by_cases valid : TransferRangeValid jl.desc.openFile.offset iovecs.request
        · have svalid : TransferRangeValid sl.desc.openFile.offset iovecs.request := offset ▸ valid
          have jregions : FileRegionsOnly a := by
            intro key region entry page file
            rw [pages.regions] at entry
            exact regions key region entry page file
          let l := vectorSiteOf jl jmd jpresent jregular _ _ jcontents iovecs valid
          let r := vectorSiteOf sl smd spresent sregular _ _ scontents iovecs svalid
          have jready : VectorAt l raw := ⟨jl.selectedTable,jl.number,tmpfs_not_devtmpfs jtmpfs,
            ProvableZdr.Gate.LinuxLemmas.directGuard_of_tmpfs _ jtmpfs,
            vectorSeparateOfRegions (ctx := l.file.toTransfer) (by change FileRegionsOnly jl.space; rw [ja]; exact jregions) _⟩
          have sready : VectorAt r raw := ⟨sl.selectedTable,sl.number,tmpfs_not_devtmpfs stmpfs,
            ProvableZdr.Gate.LinuxLemmas.directGuard_of_tmpfs _ stmpfs,
            vectorSeparateOfRegions (ctx := r.file.toTransfer) (by change FileRegionsOnly sl.space; rw [sb]; exact regions) _⟩
          rw [vectorChecked l jready jrun,vectorChecked r sready srun,StateT.run_map,StateT.run_map]
          refine WriteCopy.Step.mapPost (stepMap Outcome.returns Outcome.returns
            (vectorTransfer_step frame pages jl sl ja sb jpresent jregular jcontents jread spresent sregular
              scontents sread offset iovecs valid svalid rest now)) ?_
          rintro _ _ u v ⟨p,q,rfl,rfl,rfl,after⟩
          exact ⟨rfl,_,rfl,after⟩
        · have sinvalid : ¬TransferRangeValid sl.desc.openFile.offset iovecs.request := offset ▸ valid
          rw [rangeRun jl jpresent jregular (tmpfs_not_devtmpfs jtmpfs) jrun valid,
            rangeRun sl spresent sregular (tmpfs_not_devtmpfs stmpfs) srun sinvalid]
          exact .both _ _ _ _ now _ ⟨rfl,_,rfl,.kept _⟩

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

/-- The open descriptions agree after both machines move the offset of the descriptor they read.
`offsetAgreeAt` (`Src.GrowFile`) over the two descriptor readers. -/
private theorem offsetAgreeDesc {tid : Tid} {j s : KernelData} {jt st : Task} {raw : RawArguments}
    (files : OpenAgree tid j s) (jcur : j.current = some tid) (scur : s.current = some tid)
    (jfound : j.task? tid = some jt) (sfound : s.task? tid = some st)
    (jrows : ChildFdRows tid j) (srows : ChildFdRows tid s)
    (left : VectorReadDescriptor j raw) (right : VectorReadDescriptor s raw)
    (free : left.desc.descriptor ≠ 1 ∧ left.desc.descriptor ≠ 2) (jb sb : BackingStore) (n : Nat) :
    OpenAgree tid
      (({j with backing := jb} : KernelData).setOpenFileOffset left.desc.entry.openFileId left.desc.openFile
        (left.desc.openFile.offset + n))
      (({s with backing := sb} : KernelData).setOpenFileOffset right.desc.entry.openFileId right.desc.openFile
        (right.desc.openFile.offset + n)) := by
  have jtab : j.fileTable? jt.fileTable = some left.table := by
    simpa only [KernelData.currentFileTable?,KernelData.currentTask?,jcur,jfound,Option.bind_some] using
      left.selectedTable
  have stab : s.fileTable? st.fileTable = some right.table := by
    simpa only [KernelData.currentFileTable?,KernelData.currentTask?,scur,sfound,Option.bind_some] using
      right.selectedTable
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
  have same := left.number.trans right.number.symm
  have leftSlot : left.table.descriptors[left.desc.descriptor]? = some left.desc.entry := left.desc.descriptorPresent
  have rightSlot : right.table.descriptors[left.desc.descriptor]? = some right.desc.entry :=
    same ▸ right.desc.descriptorPresent
  have off := files.agree jfound sfound jtab stab leftSlot rightSlot left.desc.openFilePresent
    right.desc.openFilePresent
  constructor
  intro x y ta tb idx ent file rowA rowB tabA tabB slot opened
  cases Option.some.inj (jfound.symm.trans rowA)
  cases Option.some.inj (sfound.symm.trans rowB)
  cases Option.some.inj (jtab.symm.trans tabA)
  cases Option.some.inj (stab.symm.trans tabB)
  by_cases equal : left.desc.descriptor = idx
  · subst idx
    cases Option.some.inj (rightSlot.symm.trans slot)
    simp only [KernelData.setOpenFileOffset,OpenFileTable.insert,Std.TreeMap.get?_eq_getElem?,
      Std.TreeMap.getElem?_insert_self,Option.some.injEq] at opened
    subst file
    exact ⟨_,{left.desc.openFile with offset := left.desc.openFile.offset + n},leftSlot,
      by simp [KernelData.setOpenFileOffset,OpenFileTable.insert],congrArg (· + n) off.1,off.2⟩
  · have disjoint {tab : FileTable} {x y : DescriptorEntry} (aliases : EngineFdAliases tab)
        (xslot : tab.descriptors[left.desc.descriptor]? = some x) (yslot : tab.descriptors[idx]? = some y) :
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

/-- **The reply of a `readv` of a regular file**, through every growth and restart. The file holds
the same bytes on both machines and its pages lie below both allocation cursors. No access fact
of either machine is an input. Neither machine's pipes change. -/
theorem fileReadvGrowing {b0 req weights} {run : ChildRun} {loaded past j s jt st e answers finish events}
    (launch : runqLaunch gateElf b0 req weights run loaded) (ready : Sub.GenModel.EngineUserReady)
    (safe : Llama2c.PrefixSafe loaded run.tid soloPorts) (hist : AdmittedEdges loaded past s)
    (live : ∀ edge ∈ past, Ladder.exitStatus? edge.events = none)
    (site : ChildSyscallSite run j s jt st e)
    (nr : (Engine.syscallNumber e.context).toNat = Llama2c.SYS_readv)
    (jl : VectorReadDescriptor j.external (Engine.syscallArguments e.context))
    (sl : VectorReadDescriptor s.external (Engine.syscallArguments e.context)) {bytes : List UInt8}
    (jh : RegularFileHolds j.external jl.file bytes) (sh : RegularFileHolds s.external sl.file bytes)
    (jlow : InodeAllocated j.external jl.file) (slow : InodeAllocated s.external sl.file)
    (small : ((Engine.syscallArguments e.context).arg3.setWidth 32).toNat ≤ fastIovCount)
    (actual : Engine.step P j (.reply answers) = .next finish events) :
    ∃ next, Engine.step P s (.reply answers) = .next next events ∧
      SameChildStep run.tid run.sink soloPorts.sink ⟨j,.reply answers,finish,events⟩
        ⟨s,.reply answers,next,events⟩ ∧
      runSem run (engineSocketView finish) next ∧
      finish.external.pipes = j.external.pipes ∧ next.external.pipes = s.external.pipes := by
  have mask : e.context.get .rax &&& 0xffffffff = Readv.number :=
    (maskedSyscallNumber e).trans (BitVec.eq_of_toNat_eq nr)
  have free : jl.desc.descriptor ≠ 1 ∧ jl.desc.descriptor ≠ 2 := by
    have used := (readvArguments site nr).1
    rw [jl.number]
    constructor <;> intro bad <;> rw [bad] at used <;> revert used <;> decide
  have offsets := readerOffsets site jl sl
  let Q : KernelData → KernelData → Prop := fun kj ks =>
    kj.pipes = j.external.pipes ∧ ks.pipes = s.external.pipes
  suffices one : ∀ kj ks ans, RoundSite run j.external s.external kj ks →
      FileRound st.space j.external s.external kj ks →
      Step jt.space st.space (Engine.cpuInfo P)
        (fun x y kj' ks' => x = y ∧ RoundPost run e j.external s.external x kj' ks' ∧
          ∀ v, x = .returns v → Q kj' ks')
        ((Readv.execute (Readv.Arguments.decode (Engine.syscallArguments e.context))).run
          ⟨kj,ans,[],failures jt.space [],Engine.cpuInfo P⟩)
        ((Readv.execute (Readv.Arguments.decode (Engine.syscallArguments e.context))).run
          ⟨ks,ans,[],failures st.space [],Engine.cpuInfo P⟩) by
    obtain ⟨next,step,same,sem,kj,ks,⟨jtasks,jeq⟩,⟨stasks,seq⟩,jp,sp⟩ :=
      growRetryReplyInv (FileRound st.space j.external s.external) Q launch ready safe hist live site
        (Readv.execute (Readv.Arguments.decode (Engine.syscallArguments e.context)))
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
  let src := PipePass.SourcePair.ofChildSpace rel (mappedOfPtes jalloc) (mappedOfPtes salloc) js ss
  have check : WriteCopy.Checks kj ks jt.space st.space (Engine.cpuInfo P) := fun address length answers «ends» =>
    WriteCopy.checkUserAccess_at rel jspace sspace jtask stask (mappedOfPtes jalloc) (mappedOfPtes salloc)
      limits ext.extra.repair.minimum ext.extra.repair.guardGap .read address length answers «ends» _
  have jheld : RegularFileHolds kj jl.file bytes := holdsKept jh jlow rfl round.jbytes
  have sheld : RegularFileHolds ks sl.file bytes := holdsKept sh slow rfl round.sbytes
  let jd := readerAfter jl jsp jbk x js
  let sd := readerAfter sl ssp sbk y ss
  have attempt := fileVector_step (cpu := Engine.cpuInfo P) frame pages src check jd sd jheld sheld
    (round.regions y sspace) offsets small ans []
  apply WriteCopy.Step.mapPost attempt
  rintro out _ u v ⟨rfl,value,rfl,after⟩
  refine ⟨rfl,?_⟩
  have jtarget : ∀ o, jl.desc.openFile.target ≠ .driver (.kvm o) := by
    intro o; rw [jl.target]; exact nofun
  have starget : ∀ o, sl.desc.openFile.target ≠ .driver (.kvm o) := by
    intro o; rw [sl.target]; exact nofun
  cases after with
  | kept => exact ⟨.returned _ kj ks ext files rfl rfl rfl rfl lj ls,fun _ _ => ⟨rfl,rfl⟩⟩
  | copied jb sb related jc sc =>
    exact ⟨.returned _ _ _
      (liveExternal_backing (k := kj) (s := ks) (fj := kj.openFiles) (fs := ks.openFiles) ext js ss jc sc related)
      (files.transport (fun t ht => ⟨t,ht,rfl⟩) (fun t ht => ⟨t,ht,rfl⟩)
        (fun _ => rfl) (fun _ => rfl) (fun _ f h => ⟨f,h,rfl,rfl⟩) (fun _ f h => ⟨f,h,rfl,rfl⟩))
      rfl rfl rfl rfl ⟨lj.files,lj.vms⟩ ⟨ls.files,ls.vms⟩,fun _ _ => ⟨rfl,rfl⟩⟩
  | moved jb sb n related jc sc =>
    exact ⟨.returned _ _ _ (liveExternal_backing (k := kj) (s := ks) ext js ss jc sc related)
      (offsetAgreeDesc files site.joint.current site.solo.current site.joint.found site.solo.found
        ext.extra.jointFds ext.extra.soloFds jd sd free jb sb n)
      rfl rfl rfl rfl
      (LinuxUserProofs.VM.noKvm_setOpenFileOffset (k := {kj with backing := jb}) ⟨lj.files,lj.vms⟩ _ _ _ jtarget)
      (LinuxUserProofs.VM.noKvm_setOpenFileOffset (k := {ks with backing := sb}) ⟨ls.files,ls.vms⟩ _ _ _ starget),
      fun _ _ => ⟨rfl,rfl⟩⟩

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
