import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.NetworkReadFile

/-! Socket-table irrelevance of `readv` on a regular file: the model or tokenizer description. -/

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.NetworkReadNet
open LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files LinuxUserProofs LinuxUserProofs.VM

variable {F : KernelData → Prop} {S : SocketTable}

theorem iovecsAccessible_lift (space : AddressSpace) (K : KernelData) (access : AddressSpace.Access)
    (buffers : List Iovec) :
    iovecsAccessible space ({K with sockets := S} : KernelData) access buffers =
      iovecsAccessible space K access buffers := by
  induction buffers with
  | nil => rfl
  | cons b rest ih => simp only [iovecsAccessible,ih]

/-- A `readv` regular-file context on the kernel with socket table `S`. -/
abbrev liftIov {K : KernelData} {T : ReadIovecTransferContext} (r : ReadIovecRegularContext K T) :
    ReadIovecRegularContext ({K with sockets := S} : KernelData) T :=
  ⟨r.size,r.pages,r.regular,r.contentsPresent,r.bound,by rw [iovecsAccessible_lift]; exact r.bound_eq⟩

theorem liftIov_destinationFollowsSource {K : KernelData} {T : ReadIovecTransferContext}
    (r : ReadIovecRegularContext K T) :
    (liftIov (S := S) r).destinationFollowsSource = r.destinationFollowsSource := rfl

theorem liftIov_size {K : KernelData} {T : ReadIovecTransferContext} (r : ReadIovecRegularContext K T) :
    (liftIov (S := S) r).size = r.size := rfl

theorem liftIov_bound {K : KernelData} {T : ReadIovecTransferContext} (r : ReadIovecRegularContext K T) :
    (liftIov (S := S) r).bound = r.bound := rfl

theorem tf_checkIovecsAccess (access : AddressSpace.Access) (buffers : List Iovec) (n : Nat) :
    TF F S (checkIovecsAccess access buffers n) (checkIovecsAccess access buffers n) := by
  induction buffers generalizing n with
  | nil => simp only [checkIovecsAccess]; exact tf_pure _
  | cons b rest ih =>
    cases n with
    | zero => simp only [checkIovecsAccess]; exact tf_pure _
    | succ n => simp only [checkIovecsAccess]; exact tf_bind (tf_checkUserAccess _ _ _) fun _ => ih _

theorem readIovecRegular_known {k : KernelData} {T : ReadIovecTransferContext} (reg : T.kind = .regular)
    {size : Nat} {pages : Std.TreeMap Nat BackingStore.PageId compare}
    (present : k.fileSystem.contents.get? T.file = some (.known size pages)) :
    readIovecRegularContext? k T = some ⟨size,pages,reg,present,_,rfl⟩ := by
  unfold readIovecRegularContext?
  split
  · split
    · next size' pages' p => rw [present] at p; cases p; rfl
    · next p => rw [present] at p; cases p
    · next p => rw [present] at p; cases p
  all_goals next h => rw [h] at reg; cases reg

theorem readIovecRegular_none {k : KernelData} {T : ReadIovecTransferContext}
    (absent : ∀ size pages, T.kind = .regular → k.fileSystem.contents.get? T.file ≠ some (.known size pages)) :
    readIovecRegularContext? k T = none := by
  unfold readIovecRegularContext?
  split
  · next reg =>
    split
    · next size pages p => exact (absent size pages reg p).elim
    · rfl
    · rfl
  all_goals rfl

theorem readIovecRegularContext_lift (K : KernelData) (T : ReadIovecTransferContext) :
    readIovecRegularContext? ({K with sockets := S} : KernelData) T =
      (readIovecRegularContext? K T).map liftIov := by
  by_cases reg : T.kind = .regular
  · cases present : K.fileSystem.contents.get? T.file with
    | none =>
      have absent : ∀ size pages, T.kind = .regular →
          K.fileSystem.contents.get? T.file ≠ some (.known size pages) :=
        fun _ _ _ h => by rw [present] at h; cases h
      rw [readIovecRegular_none (k := ({K with sockets := S} : KernelData)) absent,readIovecRegular_none absent]
      try rfl
    | some c =>
      cases c with
      | known size pages =>
        rw [readIovecRegular_known (k := ({K with sockets := S} : KernelData)) reg present,
          readIovecRegular_known reg present]
        simp only [Option.map_some,iovecsAccessible_lift]
      | unknown x =>
        have absent : ∀ size pages, T.kind = .regular →
            K.fileSystem.contents.get? T.file ≠ some (.known size pages) :=
          fun _ _ _ h => by rw [present] at h; cases h
        rw [readIovecRegular_none (k := ({K with sockets := S} : KernelData)) absent,readIovecRegular_none absent]
        try rfl
  · have absent : ∀ size pages, T.kind = .regular →
        K.fileSystem.contents.get? T.file ≠ some (.known size pages) :=
      fun _ _ r => (reg r).elim
    rw [readIovecRegular_none (k := ({K with sockets := S} : KernelData)) absent,readIovecRegular_none absent]
    try rfl

theorem writeIovecBytes_lift (K : KernelData) (buffers : List Iovec) (bytes : List UInt8) :
    writeIovecBytes ({K with sockets := S} : KernelData) buffers bytes =
      (writeIovecBytes K buffers bytes).map fun k => {k with sockets := S} := by
  induction buffers generalizing K bytes with
  | nil => rfl
  | cons b rest ih =>
    cases bytes with
    | nil => rfl
    | cons x xs =>
      simp only [writeIovecBytes]
      rw [copyToUser_lift]
      cases h : K.copyToUser b.address ((x :: xs).take b.length) with
      | none => rfl
      | some k' => exact ih k' _

theorem writeIovecBytes_rows {K k' : KernelData} {buffers : List Iovec} {bytes : List UInt8}
    (h : writeIovecBytes K buffers bytes = some k') : Rows K k' := by
  induction buffers generalizing K bytes with
  | nil => cases h; exact Rows.refl _
  | cons b rest ih =>
    cases bytes with
    | nil => cases h; exact Rows.refl _
    | cons x xs =>
      simp only [writeIovecBytes] at h
      cases hc : K.copyToUser b.address ((x :: xs).take b.length) with
      | none => rw [hc] at h; cases h
      | some k1 =>
        rw [hc] at h
        exact (copyToUser_rows hc).trans (ih h)

/-! ## The reply choice of `readv` on another socket table -/

/-- `Readv.Choice.read` over the transfer context, the request and the position alone. -/
def readvChoiceT (kernel : KernelData) (T : ReadIovecTransferContext) (request position : Nat)
    (hr : request = T.iovecs.request) (hp : position = T.position)
    (regular : Option (ReadIovecRegularContext kernel T)) :
    SysM (TransferChoice .read .current ReadError (ReadIovecTransferSuccess kernel T)
      (ReadIovecTransferStopped kernel T)) := do
  match ← readAnswer with
  | .error error =>
    let some failure := ReadError.ofErrno? error | throw (.input .invalid)
    if failure == .copyFault && regular.any fun regular =>
        faultsAtFirstByte request regular.size position
          regular.bound then
      throw (.input .invalid)
    return .failedBeforeTransfer failure
  | .value count =>
    let some regular := regular | throw (.gap "regular-file readv contents are unknown")
    if bounded : count ≤ regular.bound then
      match ← readAnswer with
      | .ok =>
        let zeroAllowed := request = 0 ∨ regular.size ≤ position
        if faultsAtFirstByte request regular.size position
            regular.bound then
          return .stoppedDuringTransfer ⟨regular, ⟨count, bounded⟩⟩
        let some count := transferCount? count regular.bound zeroAllowed
          | throw (.input .invalid)
        return .transferred ⟨regular, ⟨count.val, count.bounded, fun z => by
          rw [← hr, ← hp]; exact count.allowedOfZero z⟩⟩
      | .error error =>
        if faultsAtFirstByte request regular.size position
            regular.bound then throw (.input .invalid)
        if _fault : error = Errno.EFAULT then
          return .stoppedDuringTransfer ⟨regular, ⟨count, bounded⟩⟩
        else throw (.input .invalid)
      | _ => throw (.input .invalid)
    else throw (.input .invalid)
  | _ => throw (.input .invalid)

theorem readvChoice_eq {K : KernelData} {table : FileTable} (ctx : Readv.Context K table)
    (regular : Option (ReadIovecRegularContext K ctx.toTransfer)) :
    Readv.Choice.read K ctx regular =
      readvChoiceT K ctx.toTransfer ctx.iovecs.request ctx.openFile.offset rfl rfl regular := by
  unfold Readv.Choice.read readvChoiceT
  refine congrArg (readAnswer >>= ·) (funext fun a => ?_)
  cases a
  case error e => cases ReadError.ofErrno? e <;> rfl
  case value count =>
    cases regular with
    | none => rfl
    | some r =>
      dsimp only
      by_cases b : count ≤ r.bound
      · simp only [b,dite_true]
        refine congrArg (readAnswer >>= ·) (funext fun a => ?_)
        cases a
        case ok =>
          dsimp only
          by_cases f : faultsAtFirstByte ctx.iovecs.request r.size ctx.openFile.offset r.bound = true
          · simp only [f,↓reduceIte]
            try rfl
          · simp only [f,Bool.false_eq_true,↓reduceIte]
            cases transferCount? count r.bound (ctx.iovecs.request = 0 ∨ r.size ≤ ctx.openFile.offset) <;> rfl
        all_goals rfl
      · simp only [b,dite_false]
        try rfl
  all_goals rfl

/-- A `readv` reply choice on the kernel with socket table `S`. -/
def liftChoiceV {K : KernelData} {T : ReadIovecTransferContext} :
    TransferChoice .read .current ReadError (ReadIovecTransferSuccess K T) (ReadIovecTransferStopped K T) →
    TransferChoice .read .current ReadError (ReadIovecTransferSuccess ({K with sockets := S} : KernelData) T)
      (ReadIovecTransferStopped ({K with sockets := S} : KernelData) T)
  | .failedBeforeTransfer f => .failedBeforeTransfer f
  | .transferred s => .transferred ⟨liftIov s.regular,s.count⟩
  | .stoppedDuringTransfer s => .stoppedDuringTransfer ⟨liftIov s.regular,s.copied⟩

theorem tfq_readvChoice_bind {β : Type} {Q : β → KernelData → Prop} {K : KernelData}
    {T : ReadIovecTransferContext} (request position : Nat) (hr : request = T.iovecs.request)
    (hp : position = T.position) (opt : Option (ReadIovecRegularContext K T))
    {kj : TransferChoice .read .current ReadError (ReadIovecTransferSuccess ({K with sockets := S} : KernelData) T)
      (ReadIovecTransferStopped ({K with sockets := S} : KernelData) T) → SysM β}
    {ks : TransferChoice .read .current ReadError (ReadIovecTransferSuccess K T) (ReadIovecTransferStopped K T) →
      SysM β}
    (next : ∀ a, TFQ F Q S (kj (liftChoiceV a)) (ks a)) :
    TFQ F Q S (readvChoiceT ({K with sockets := S} : KernelData) T request position hr hp (opt.map liftIov) >>= kj)
      (readvChoiceT K T request position hr hp opt >>= ks) := by
  unfold readvChoiceT
  cases opt with
  | none =>
    simp only [Option.map_none,Option.any_none,Bool.and_false,bind_assoc]
    refine tfq_tf_bind tf_readAnswer fun a => ?_
    repeat' first
      | exact next (.failedBeforeTransfer _)
      | with_reducible exact tfq_throw _
      | with_reducible exact tfq_throw_bind _ _ _
      | ((with_reducible refine tfq_tf_bind ?_ (fun _ => ?_)); · repeat' tf_step)
      | split
      | simp only [pure_bind,bind_assoc]
      | dsimp only
  | some r =>
    simp only [Option.map_some,Option.any_some,liftIov_size,liftIov_bound,bind_assoc]
    refine tfq_tf_bind tf_readAnswer fun a => ?_
    repeat' first
      | exact next (.failedBeforeTransfer _)
      | exact next (.transferred ⟨r,_⟩)
      | exact next (.stoppedDuringTransfer ⟨r,_⟩)
      | with_reducible exact tfq_throw _
      | with_reducible exact tfq_throw_bind _ _ _
      | ((with_reducible refine tfq_tf_bind ?_ (fun _ => ?_)); · repeat' tf_step)
      | (exfalso; simp_all only [Option.some.injEq,forall_eq']; done)
      | (simp_all only [Option.some.injEq]; exact next (.transferred ⟨r,_⟩))
      | split
      | simp only [pure_bind,bind_assoc]
      | dsimp only

/-! ## The effects of `readv` on a regular file -/

theorem tfqv_effect_failed {k0 K : KernelData} (noKvm : NoKvm k0) {table : FileTable}
    (ctxJ : Readv.Context ({K with sockets := S} : KernelData) table) (ctxS : Readv.Context K table)
    (failure : ReadError) :
    TFQ (Rows k0) (fun _ k => FilePost k0 k) S
      (Readv.effect {K with sockets := S} ctxJ (.failedBeforeTransfer failure))
      (Readv.effect K ctxS (.failedBeforeTransfer failure)) := by
  simp only [Readv.effect]
  exact tfq_pure _ fun _ h => filePost_of_rows noKvm h

theorem tfqv_effect_transferred {k0 K : KernelData} (noKvm : NoKvm k0) (rowsK : Rows k0 K) {table : FileTable}
    (ctxJ : Readv.Context ({K with sockets := S} : KernelData) table) (ctxS : Readv.Context K table)
    (tJ : ReadIovecTransferSuccess {K with sockets := S} ctxJ.toTransfer)
    (tS : ReadIovecTransferSuccess K ctxS.toTransfer)
    (bufs : ctxJ.iovecs.buffers = ctxS.iovecs.buffers) (fid : ctxJ.entry.openFileId = ctxS.entry.openFileId)
    (file : ctxJ.openFile = ctxS.openFile) (pos : ctxJ.toTransfer.position = ctxS.toTransfer.position)
    (cnt : tJ.count.val = tS.count.val) (size : tJ.regular.size = tS.regular.size)
    (pages : tJ.regular.pages = tS.regular.pages) :
    TFQ (Rows k0) (fun _ k => FilePost k0 k) S
      (Readv.effect {K with sockets := S} ctxJ (.transferred tJ)) (Readv.effect K ctxS (.transferred tS)) := by
  simp only [Readv.effect]
  have bytes : readIovecTransferBytes {K with sockets := S} tJ.regular tJ.count.val =
      readIovecTransferBytes K tS.regular tS.count.val := by
    unfold readIovecTransferBytes
    rw [cnt,size,pages,pos]
  rw [bytes,bufs,fid,file,cnt,writeIovecBytes_lift]
  cases h : writeIovecBytes K ctxS.iovecs.buffers (readIovecTransferBytes K tS.regular tS.count.val) with
  | none => exact tfq_throw _
  | some k' =>
    dsimp only [Option.map_some]
    rw [setOpenFileOffset_lift]
    exact tfq_applyEffect (Q := fun _ k => FilePost k0 k) _
      (filePost_moved noKvm rowsK (writeIovecBytes_rows h) _ ctxS.targetIsFile _)

theorem tfqv_effect_stopped {k0 K : KernelData} (noKvm : NoKvm k0) (rowsK : Rows k0 K) {table : FileTable}
    (ctxJ : Readv.Context ({K with sockets := S} : KernelData) table) (ctxS : Readv.Context K table)
    (tJ : ReadIovecTransferStopped {K with sockets := S} ctxJ.toTransfer)
    (tS : ReadIovecTransferStopped K ctxS.toTransfer)
    (bufs : ctxJ.iovecs.buffers = ctxS.iovecs.buffers) (fid : ctxJ.entry.openFileId = ctxS.entry.openFileId)
    (file : ctxJ.openFile = ctxS.openFile) (pos : ctxJ.toTransfer.position = ctxS.toTransfer.position)
    (cnt : tJ.copied.val = tS.copied.val) (size : tJ.regular.size = tS.regular.size)
    (pages : tJ.regular.pages = tS.regular.pages) :
    TFQ (Rows k0) (fun _ k => FilePost k0 k) S
      (Readv.effect {K with sockets := S} ctxJ (.stoppedDuringTransfer tJ))
      (Readv.effect K ctxS (.stoppedDuringTransfer tS)) := by
  simp only [Readv.effect]
  have bytes : readIovecTransferBytes {K with sockets := S} tJ.regular tJ.copied.val =
      readIovecTransferBytes K tS.regular tS.copied.val := by
    unfold readIovecTransferBytes
    rw [cnt,size,pages,pos]
  rw [bytes,bufs,fid,file,cnt,writeIovecBytes_lift]
  cases h : writeIovecBytes K ctxS.iovecs.buffers (readIovecTransferBytes K tS.regular tS.copied.val) with
  | none => exact tfq_throw _
  | some k' =>
    dsimp only [Option.map_some]
    rw [setOpenFileOffset_lift]
    refine tfq_ite _ ?_ ?_
    · exact tfq_applyEffect (Q := fun _ k => FilePost k0 k) _
        (filePost_of_rows noKvm (rowsK.trans (writeIovecBytes_rows h)))
    · exact tfq_applyEffect (Q := fun _ k => FilePost k0 k) _
        (filePost_moved noKvm rowsK (writeIovecBytes_rows h) _ ctxS.targetIsFile _)

/-! ## `readv` of a regular file -/

theorem tfq_readvExecuteFile (k0 K : KernelData) (noKvm : NoKvm k0) (rowsK : Rows k0 K) {table : FileTable}
    (fd : Nat) (entry : DescriptorEntry) (offset : Nat) (status : BitVec 32) (inode : FileId)
    (slot : table.descriptors.get? fd = some entry)
    (openedJ : ({K with sockets := S} : KernelData).openFiles.openFiles.get? entry.openFileId =
      some ⟨.file inode,offset,status⟩)
    (openedS : K.openFiles.openFiles.get? entry.openFileId = some ⟨.file inode,offset,status⟩)
    (space : AddressSpace) (vector : BitVec 64) (count : BitVec 32) :
    TFQ (Rows k0) (fun _ k => FilePost k0 k) S
      (Readv.executeFile (⟨fd,entry,⟨.file inode,offset,status⟩,slot,openedJ⟩ :
        DescriptorContext ({K with sockets := S} : KernelData) table) space vector count)
      (Readv.executeFile (⟨fd,entry,⟨.file inode,offset,status⟩,slot,openedS⟩ : DescriptorContext K table)
        space vector count) := by
  unfold Readv.executeFile
  refine tfq_tf_bind (tf_importUserIovecs _ _) fun imported => ?_
  split
  · exact tfq_pure _ fun _ h => filePost_of_rows noKvm h
  · exact tfq_pure _ fun _ h => filePost_of_rows noKvm h
  rename_i iovecs
  simp only [pure_bind]
  cases hm : K.fileSystem.metadata.get? inode with
  | none =>
    rw [readFileContext_none (k := {K with sockets := S}) _ rfl hm,readFileContext_none (k := K) _ rfl hm]
    exact tfq_throw _
  | some md =>
  rw [readFileContext_some (k := {K with sockets := S}) _ rfl hm,readFileContext_some (k := K) _ rfl hm]
  dsimp only
  refine tfq_tf_bind (tf_gapOnDevice _ _) fun _ => ?_
  split
  rotate_left
  · exact tfq_pure _ fun _ h => filePost_of_rows noKvm h
  split
  rotate_left
  · exact tfq_pure _ fun _ h => filePost_of_rows noKvm h
  -- lean-x86: the O_DIRECT guard, on the same description on both sides.
  refine tfq_tf_bind ?_ fun _ => ?_
  · unfold gapOnDirectTransfer
    dsimp only
    repeat' tf_step
  refine tfq_ite _ (tfq_pure _ fun _ h => filePost_of_rows noKvm h) ?_
  simp only [readvChoice_eq]
  simp only [Readv.Context.toTransfer,readIovecRegularContext_lift]
  obtain ⟨opt,hopt⟩ : ∃ o, readIovecRegularContext? K ⟨space,inode,md.kind,iovecs,offset⟩ = o := ⟨_,rfl⟩
  simp only [hopt]
  cases opt with
  | none =>
    simp only [Option.map_none,Option.any_none,Bool.false_eq_true,↓reduceIte]
    refine tfq_readvChoice_bind _ _ _ _ (opt := none) fun a => ?_
    cases a
    · exact tfqv_effect_failed noKvm _ _ _
    · refine tfqv_effect_transferred noKvm rowsK _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> rfl
    · refine tfqv_effect_stopped noKvm rowsK _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> rfl
  | some r =>
    simp only [Option.map_some,Option.any_some,liftIov_destinationFollowsSource]
    refine tfq_ite _ (tfq_throw_bind _ _ _) ?_
    refine tfq_tf_bind (tf_checkIovecsAccess _ _ _) fun _ => ?_
    refine tfq_readvChoice_bind _ _ _ _ (opt := some r) fun a => ?_
    cases a
    · exact tfqv_effect_failed noKvm _ _ _
    · refine tfqv_effect_transferred noKvm rowsK _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> rfl
    · refine tfqv_effect_stopped noKvm rowsK _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> rfl

/-- `readv` on a regular file after the descriptor lookup. -/
def fileReadvTail {K : KernelData} {table : FileTable} (d : DescriptorContext K table) (space : AddressSpace)
    (vector : BitVec 64) (count : BitVec 32) : SysM Outcome :=
  if d.openFile.Readable then Outcome.returns <$> Readv.executeFile d space vector count
  else pure (.returns Errno.EBADF.result)

theorem checkReadVector_file_bind {K : KernelData} {table : FileTable} (d : DescriptorContext K table)
    {inode : FileId} (target : d.openFile.target = .file inode) (space : AddressSpace) (vector : BitVec 64)
    (count : BitVec 32) (g : Except (BitVec 64) (ReadAccess d) → SysM Outcome)
    (gErr : ∀ r, g (.error r) = pure (.returns r))
    (gOk : ∀ a, g (.ok a) = FileOperations.readv d space vector count) :
    checkReadVector "readv" d >>= g = fileReadvTail d space vector count := by
  rcases d with ⟨fd, entry, ⟨tgt, offset, status⟩, slot, opened⟩
  dsimp only at target
  subst target
  unfold checkReadVector transferSupport fileReadvTail
  by_cases r : OpenFile.Readable ⟨.file inode, offset, status⟩
  · simp only [OpenFile.readable?, r, dite_true, ite_true, OpenTarget.properties, pure_bind, gOk]
    rfl
  · simp only [OpenFile.readable?, r, dite_false, ite_false, pure_bind, gErr]

theorem tfq_checkReadVector_file (k0 K : KernelData) (noKvm : NoKvm k0) (rowsK : Rows k0 K) {table : FileTable}
    {fd : Nat} {entry : DescriptorEntry} {offset : Nat} {status : BitVec 32} {inode : FileId}
    (slot : table.descriptors.get? fd = some entry)
    (openedJ : ({K with sockets := S} : KernelData).openFiles.openFiles.get? entry.openFileId =
      some ⟨.file inode,offset,status⟩)
    (openedS : K.openFiles.openFiles.get? entry.openFileId = some ⟨.file inode,offset,status⟩)
    (space : AddressSpace) (vector : BitVec 64) (count : BitVec 32)
    (gJ : Except (BitVec 64) (ReadAccess (⟨fd,entry,⟨.file inode,offset,status⟩,slot,openedJ⟩ :
      DescriptorContext ({K with sockets := S} : KernelData) table)) → SysM Outcome)
    (gS : Except (BitVec 64) (ReadAccess (⟨fd,entry,⟨.file inode,offset,status⟩,slot,openedS⟩ :
      DescriptorContext K table)) → SysM Outcome)
    (gJErr : ∀ r, gJ (.error r) = pure (.returns r))
    (gJOk : ∀ a, gJ (.ok a) = FileOperations.readv (⟨fd,entry,⟨.file inode,offset,status⟩,slot,openedJ⟩ :
      DescriptorContext ({K with sockets := S} : KernelData) table) space vector count)
    (gSErr : ∀ r, gS (.error r) = pure (.returns r))
    (gSOk : ∀ a, gS (.ok a) = FileOperations.readv (⟨fd,entry,⟨.file inode,offset,status⟩,slot,openedS⟩ :
      DescriptorContext K table) space vector count) :
    TFQ (Rows k0) (FileDone k0) S (checkReadVector "readv" _ >>= gJ) (checkReadVector "readv" _ >>= gS) := by
  rw [checkReadVector_file_bind _ rfl space vector count gJ gJErr gJOk,
    checkReadVector_file_bind _ rfl space vector count gS gSErr gSOk]
  unfold fileReadvTail
  refine tfq_ite _ (tfq_map_returns ?_) (tfq_pure _ fun _ h => fileDone_of_rows noKvm _ h)
  exact tfq_readvExecuteFile k0 K noKvm rowsK fd entry offset status inode slot openedJ openedS space vector count

theorem tfq_readvExecute_file (k0 : KernelData) (noKvm : NoKvm k0) {table : FileTable} {entry : DescriptorEntry}
    {file : OpenFile} {inode : FileId} (args : Readv.Arguments) (files : k0.currentFileTable? = some table)
    (slot : table.descriptors.get? args.descriptor.toNat = some entry)
    (opened : k0.openFiles.openFiles.get? entry.openFileId = some file) (target : file.target = .file inode) :
    TFQ (Rows k0) (FileDone k0) S (Readv.execute args) (Readv.execute args) := by
  obtain ⟨tgt,offset,status⟩ := file
  dsimp only at target
  subst target
  unfold Readv.execute
  refine tfq_get_bind fun c held => ?_
  dsimp only
  refine tfq_getFileTable_bind (fun k h => (Rows.currentFileTable h).trans files) ?_
  refine tfq_tf_bind tf_getAddressSpace fun space => ?_
  have openedS : c.kernel.openFiles.openFiles.get? entry.openFileId = some ⟨.file inode,offset,status⟩ := by
    rw [held.2.2.2.1]; exact opened
  refine tfq_descriptorContext_bind (kj := (lift S c).kernel) slot openedS openedS ?_
  dsimp only
  refine tfq_checkReadVector_file (S := S) k0 c.kernel noKvm held slot openedS openedS space args.vector args.count
    _ _ ?_ ?_ ?_ ?_ <;>
    exact fun _ => rfl

theorem execute_readv_file {S : SocketTable} (k0 : KernelData) (noKvm : NoKvm k0)
    {table : FileTable} {entry : DescriptorEntry} {file : OpenFile} {inode : FileId} (raw : RawArguments)
    (files : k0.currentFileTable? = some table)
    (slot : table.descriptors.get? (raw.arg1.setWidth 32).toNat = some entry)
    (opened : k0.openFiles.openFiles.get? entry.openFileId = some file) (target : file.target = .file inode)
    (answers : List Answer) (cpu : CpuInfo) :
    Syscalls.execute {k0 with sockets := S} Readv.number raw answers cpu =
      (Syscalls.execute k0 Readv.number raw answers cpu).map (liftResult S) ∧
    ∀ r, Syscalls.execute k0 Readv.number raw answers cpu = .ok r → Finish k0 r.outcome r.kernel := by
  have wrap : ∀ k, Syscalls.execute k Readv.number raw answers cpu =
      runOutcome k answers (withDriverReleaseOnReturn (growingStacks (Readv.execute (Readv.Arguments.decode raw)))) cpu :=
    fun _ => rfl
  rw [wrap,wrap]
  exact runOutcome_lift (tfq_release_file k0 (tfq_growingStacks
    (fun k _ _ _ _ _ held => held.trans (grow_rows _ _ _ _ _ _))
    (tfq_readvExecute_file k0 noKvm _ files slot opened target))) (Rows.refl k0) answers cpu

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.NetworkReadNet
