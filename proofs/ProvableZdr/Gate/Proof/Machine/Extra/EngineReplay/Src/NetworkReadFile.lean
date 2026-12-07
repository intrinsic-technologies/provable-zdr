import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.NetworkReadStep

/-! Socket-table irrelevance of `read` on a regular file: the model or tokenizer description. The
handler's kernel-indexed contexts are rebuilt on both sides; the regular-file context and the reply
choice carry over through `liftReg` and `liftChoice`. -/

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.NetworkReadNet
open LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files LinuxUserProofs LinuxUserProofs.VM

variable {F : KernelData → Prop} {S : SocketTable}

/-- What a file read leaves: the caller's selection and task rows, and no KVM object. -/
def FilePost (k0 k : KernelData) : Prop := k.current = k0.current ∧ k.tasks = k0.tasks ∧ NoKvm k

/-- A file read returns, with `FilePost`. -/
def FileDone (k0 : KernelData) (o : Outcome) (k : KernelData) : Prop := (∃ v, o = .returns v) ∧ FilePost k0 k

theorem filePost_of_rows {k0 k : KernelData} (noKvm : NoKvm k0) (h : Rows k0 k) : FilePost k0 k :=
  ⟨h.1,h.2.1,⟨fun id f found => noKvm.files id f (by rw [← h.2.2.2.1]; exact found),
    by rw [h.2.2.2.2]; exact noKvm.vms⟩⟩

theorem fileDone_of_rows {k0 k : KernelData} (noKvm : NoKvm k0) (v : BitVec 64) (h : Rows k0 k) :
    FileDone k0 (.returns v) k := ⟨⟨v,rfl⟩,filePost_of_rows noKvm h⟩

theorem tfq_map_returns {k0 : KernelData} {mj ms : SysM (BitVec 64)}
    (h : TFQ (Rows k0) (fun _ k => FilePost k0 k) S mj ms) :
    TFQ (Rows k0) (FileDone k0) S (Outcome.returns <$> mj) (Outcome.returns <$> ms) := by
  intro c held
  obtain ⟨eq,keep⟩ := h c held
  rw [StateT.run_map,StateT.run_map,eq]
  cases ran : ms.run c with
  | error e => exact ⟨rfl,fun _ _ fin => by cases fin⟩
  | ok p => exact ⟨rfl,fun _ _ fin => by cases fin; exact ⟨⟨_,rfl⟩,keep _ _ ran⟩⟩

theorem tfq_applyEffect {Q : BitVec 64 → KernelData → Prop} (v : BitVec 64) {k : KernelData}
    (post : Q v k) : TFQ F Q S (applyEffect (.returning v {k with sockets := S})) (applyEffect (.returning v k)) :=
  fun _ _ => ⟨rfl,fun _ _ fin => by cases fin; exact post⟩

theorem setOpenFileOffset_lift (k : KernelData) (id : OpenFileId) (f : OpenFile) (n : Nat) :
    ({k with sockets := S} : KernelData).setOpenFileOffset id f n = {k.setOpenFileOffset id f n with sockets := S} :=
  rfl

theorem readFileContext_some {k : KernelData} {table : FileTable} (d : DescriptorContext k table)
    {inode : FileId} {md : FileMetadata} (target : d.openFile.target = .file inode)
    (known : k.fileSystem.metadata.get? inode = some md) :
    fileContext? k d = some ⟨d,inode,md,target,known⟩ := by
  unfold fileContext?
  split
  · next file h =>
    rw [h] at target
    cases target
    split
    · next md' p => rw [known] at p; cases p; rfl
    · next p => rw [known] at p; cases p
  all_goals next h => rw [h] at target; cases target

theorem readFileContext_none {k : KernelData} {table : FileTable} (d : DescriptorContext k table)
    {inode : FileId} (target : d.openFile.target = .file inode)
    (known : k.fileSystem.metadata.get? inode = none) :
    fileContext? k d = none := by
  unfold fileContext?
  split
  · next file h =>
    rw [h] at target
    cases target
    split
    · next md' p => rw [known] at p; cases p
    · rfl
  all_goals rfl

theorem readRegular_known {k : KernelData} {T : ReadTransferContext} (reg : T.kind = .regular) {size : Nat}
    {pages : Std.TreeMap Nat BackingStore.PageId compare}
    (present : k.fileSystem.contents.get? T.file = some (.known size pages)) :
    readRegularContext? k T = some ⟨size,pages,reg,present,_,rfl⟩ := by
  unfold readRegularContext?
  split
  · split
    · next size' pages' p => rw [present] at p; cases p; rfl
    · next p => rw [present] at p; cases p
    · next p => rw [present] at p; cases p
  all_goals next h => rw [h] at reg; cases reg

theorem readRegular_none {k : KernelData} {T : ReadTransferContext}
    (absent : ∀ size pages, T.kind = .regular → k.fileSystem.contents.get? T.file ≠ some (.known size pages)) :
    readRegularContext? k T = none := by
  unfold readRegularContext?
  split
  · next reg =>
    split
    · next size pages p => exact (absent size pages reg p).elim
    · rfl
    · rfl
  all_goals rfl

theorem tf_gapOnDevice (call : String) (md : FileMetadata) :
    TF F S (gapOnDeviceNodeOrDevtmpfsFile call md) (gapOnDeviceNodeOrDevtmpfsFile call md) := by
  unfold gapOnDeviceNodeOrDevtmpfsFile deviceNodeGap
  repeat' tf_step

/-- Unfold the kernel's private regular-file read effect by its definition. An equation theorem
realized here would be reused by `unfold` in every later module, where it does not rewrite. -/
local macro "unfold_file_effect" : tactic =>
  `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore `LinuxUser.Syscalls.Files.Read.Targets
    `LinuxUser.Syscalls.Files.Read.FileTarget.effect)))

/-- The kernel a read's copy and offset move leave. -/
theorem filePost_moved {k0 K k' : KernelData} (noKvm : NoKvm k0) (rowsK : Rows k0 K)
    (copied : Rows K k') (fid : OpenFileId) {f : OpenFile} {inode : FileId} (target : f.target = .file inode)
    (n : Nat) : FilePost k0 (k'.setOpenFileOffset fid f n) := by
  have post := filePost_of_rows noKvm (rowsK.trans copied)
  exact ⟨post.1,post.2.1,LinuxUserProofs.VM.noKvm_setOpenFileOffset post.2.2 fid f n (fun o => by rw [target]; exact nofun)⟩

theorem tfq_effect_failed {k0 K : KernelData} (noKvm : NoKvm k0) {table : FileTable}
    (ctxJ : Read.FileTarget.Context {K with sockets := S} table) (ctxS : Read.FileTarget.Context K table)
    (failure : ReadError) :
    TFQ (Rows k0) (FileDone k0) S
      (Outcome.returns <$> Read.effect {K with sockets := S} (.file ctxJ) (.failedBeforeTransfer failure))
      (Outcome.returns <$> Read.effect K (.file ctxS) (.failedBeforeTransfer failure)) := by
  refine tfq_map_returns ?_
  simp only [Read.effect]
  unfold_file_effect
  exact tfq_pure _ fun _ h => filePost_of_rows noKvm h

theorem tfq_effect_transferred {k0 K : KernelData} (noKvm : NoKvm k0) (rowsK : Rows k0 K) {table : FileTable}
    (ctxJ : Read.FileTarget.Context {K with sockets := S} table) (ctxS : Read.FileTarget.Context K table)
    (tJ : ReadTransferSuccess {K with sockets := S} ctxJ.toTransfer) (tS : ReadTransferSuccess K ctxS.toTransfer)
    (buf : ctxJ.buffer = ctxS.buffer) (fid : ctxJ.entry.openFileId = ctxS.entry.openFileId)
    (file : ctxJ.openFile = ctxS.openFile) (pos : ctxJ.toTransfer.position = ctxS.toTransfer.position)
    (cnt : tJ.count.val = tS.count.val) (size : tJ.regular.size = tS.regular.size)
    (pages : tJ.regular.pages = tS.regular.pages) :
    TFQ (Rows k0) (FileDone k0) S
      (Outcome.returns <$> Read.effect {K with sockets := S} (.file ctxJ) (.transferred tJ))
      (Outcome.returns <$> Read.effect K (.file ctxS) (.transferred tS)) := by
  refine tfq_map_returns ?_
  simp only [Read.effect]
  unfold_file_effect
  dsimp only
  have bytes : readTransferBytes {K with sockets := S} tJ.regular tJ.count.val =
      readTransferBytes K tS.regular tS.count.val := by
    unfold readTransferBytes
    rw [cnt,size,pages,pos]
  rw [bytes,buf,fid,file,cnt,copyToUser_lift]
  cases h : K.copyToUser ctxS.buffer (readTransferBytes K tS.regular tS.count.val) with
  | none => exact tfq_throw _
  | some k' =>
    dsimp only [Option.map_some]
    rw [setOpenFileOffset_lift]
    exact tfq_applyEffect (Q := fun _ k => FilePost k0 k) _ (filePost_moved noKvm rowsK (copyToUser_rows h) _ ctxS.targetIsFile _)

theorem tfq_effect_stopped {k0 K : KernelData} (noKvm : NoKvm k0) (rowsK : Rows k0 K) {table : FileTable}
    (ctxJ : Read.FileTarget.Context {K with sockets := S} table) (ctxS : Read.FileTarget.Context K table)
    (tJ : ReadTransferStopped {K with sockets := S} ctxJ.toTransfer) (tS : ReadTransferStopped K ctxS.toTransfer)
    (buf : ctxJ.buffer = ctxS.buffer) (fid : ctxJ.entry.openFileId = ctxS.entry.openFileId)
    (file : ctxJ.openFile = ctxS.openFile) (pos : ctxJ.toTransfer.position = ctxS.toTransfer.position)
    (cnt : tJ.copied.val = tS.copied.val) (size : tJ.regular.size = tS.regular.size)
    (pages : tJ.regular.pages = tS.regular.pages) :
    TFQ (Rows k0) (FileDone k0) S
      (Outcome.returns <$> Read.effect {K with sockets := S} (.file ctxJ) (.stoppedDuringTransfer tJ))
      (Outcome.returns <$> Read.effect K (.file ctxS) (.stoppedDuringTransfer tS)) := by
  refine tfq_map_returns ?_
  simp only [Read.effect]
  unfold_file_effect
  dsimp only
  have bytes : readTransferBytes {K with sockets := S} tJ.regular tJ.copied.val =
      readTransferBytes K tS.regular tS.copied.val := by
    unfold readTransferBytes
    rw [cnt,size,pages,pos]
  rw [bytes,buf,fid,file,cnt,copyToUser_lift]
  cases h : K.copyToUser ctxS.buffer (readTransferBytes K tS.regular tS.copied.val) with
  | none => exact tfq_throw _
  | some k' =>
    dsimp only [Option.map_some]
    rw [setOpenFileOffset_lift]
    refine tfq_ite _ ?_ ?_
    · exact tfq_applyEffect (Q := fun _ k => FilePost k0 k) _ (filePost_of_rows noKvm (rowsK.trans (copyToUser_rows h)))
    · exact tfq_applyEffect (Q := fun _ k => FilePost k0 k) _ (filePost_moved noKvm rowsK (copyToUser_rows h) _ ctxS.targetIsFile _)

theorem tfq_throw_bind {αj αs β : Type} {Q : β → KernelData → Prop} (e : Stop) (fj : αj → SysM β)
    (fs : αs → SysM β) :
    TFQ F Q S (throw e >>= fj) (throw e >>= fs) :=
  fun _ _ => ⟨rfl,fun _ _ ran => by cases ran⟩

/-! ## The regular-file context and the reply choice on another socket table -/

/-- A read's regular-file context on the kernel with socket table `S`. -/
abbrev liftReg {K : KernelData} {T : ReadTransferContext} (r : ReadRegularContext K T) :
    ReadRegularContext ({K with sockets := S} : KernelData) T :=
  ⟨r.size,r.pages,r.regular,r.contentsPresent,r.bound,r.bound_eq⟩

theorem liftReg_size {K : KernelData} {T : ReadTransferContext} (r : ReadRegularContext K T) :
    (liftReg (S := S) r).size = r.size := rfl

theorem liftReg_bound {K : KernelData} {T : ReadTransferContext} (r : ReadRegularContext K T) :
    (liftReg (S := S) r).bound = r.bound := rfl

theorem liftReg_destinationFollowsSource {K : KernelData} {T : ReadTransferContext} (r : ReadRegularContext K T) :
    (liftReg (S := S) r).destinationFollowsSource = r.destinationFollowsSource := rfl

theorem readRegularContext_lift (K : KernelData) (T : ReadTransferContext) :
    readRegularContext? ({K with sockets := S} : KernelData) T = (readRegularContext? K T).map liftReg := by
  by_cases reg : T.kind = .regular
  · cases present : K.fileSystem.contents.get? T.file with
    | none =>
      have absent : ∀ size pages, T.kind = .regular →
          K.fileSystem.contents.get? T.file ≠ some (.known size pages) :=
        fun _ _ _ h => by rw [present] at h; cases h
      rw [readRegular_none (k := ({K with sockets := S} : KernelData)) absent,readRegular_none absent]
      try rfl
    | some c =>
      cases c with
      | known size pages =>
        rw [readRegular_known (k := ({K with sockets := S} : KernelData)) reg present,readRegular_known reg present]
        try rfl
      | unknown x =>
        have absent : ∀ size pages, T.kind = .regular →
            K.fileSystem.contents.get? T.file ≠ some (.known size pages) :=
          fun _ _ _ h => by rw [present] at h; cases h
        rw [readRegular_none (k := ({K with sockets := S} : KernelData)) absent,readRegular_none absent]
        try rfl
  · have absent : ∀ size pages, T.kind = .regular →
        K.fileSystem.contents.get? T.file ≠ some (.known size pages) :=
      fun _ _ r => (reg r).elim
    rw [readRegular_none (k := ({K with sockets := S} : KernelData)) absent,readRegular_none absent]
    try rfl

/-- A read's reply choice on the kernel with socket table `S`. -/
def liftChoice {K : KernelData} {T : ReadTransferContext} {pos : TransferPosition} :
    TransferChoice .read pos ReadError (ReadTransferSuccess K T) (ReadTransferStopped K T) →
    TransferChoice .read pos ReadError (ReadTransferSuccess ({K with sockets := S} : KernelData) T)
      (ReadTransferStopped ({K with sockets := S} : KernelData) T)
  | .failedBeforeTransfer f => .failedBeforeTransfer f
  | .transferred s => .transferred ⟨liftReg s.regular,s.count⟩
  | .stoppedDuringTransfer s => .stoppedDuringTransfer ⟨liftReg s.regular,s.copied⟩

theorem tfq_readTransferChoice_bind {β : Type} {Q : β → KernelData → Prop} {K : KernelData}
    {T : ReadTransferContext} (call : String) (pos : TransferPosition) (opt : Option (ReadRegularContext K T))
    {kj : TransferChoice .read pos ReadError (ReadTransferSuccess ({K with sockets := S} : KernelData) T)
      (ReadTransferStopped ({K with sockets := S} : KernelData) T) → SysM β}
    {ks : TransferChoice .read pos ReadError (ReadTransferSuccess K T) (ReadTransferStopped K T) → SysM β}
    (next : ∀ a, TFQ F Q S (kj (liftChoice a)) (ks a)) :
    TFQ F Q S (readTransferChoice call pos ({K with sockets := S} : KernelData) T (opt.map liftReg) >>= kj)
      (readTransferChoice call pos K T opt >>= ks) := by
  unfold readTransferChoice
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
    simp only [Option.map_some,Option.any_some,liftReg_size,liftReg_bound,bind_assoc]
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

/-! ## `read` of a regular file -/

theorem tfq_readExecuteFile (k0 K : KernelData) (noKvm : NoKvm k0) (rowsK : Rows k0 K) {table : FileTable}
    (fd : Nat) (entry : DescriptorEntry) (offset : Nat) (status : BitVec 32) (inode : FileId)
    (slot : table.descriptors.get? fd = some entry)
    (openedJ : ({K with sockets := S} : KernelData).openFiles.openFiles.get? entry.openFileId =
      some ⟨.file inode,offset,status⟩)
    (openedS : K.openFiles.openFiles.get? entry.openFileId = some ⟨.file inode,offset,status⟩)
    (space : AddressSpace) (buffer count : BitVec 64) :
    TFQ (Rows k0) (FileDone k0) S
      (Read.executeFile (⟨fd,entry,⟨.file inode,offset,status⟩,slot,openedJ⟩ :
        DescriptorContext ({K with sockets := S} : KernelData) table) space buffer count)
      (Read.executeFile (⟨fd,entry,⟨.file inode,offset,status⟩,slot,openedS⟩ : DescriptorContext K table)
        space buffer count) := by
  unfold Read.executeFile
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
  · exact tfq_pure _ (fun _ h => fileDone_of_rows noKvm _ h)
  split
  rotate_left
  · exact tfq_pure _ (fun _ h => fileDone_of_rows noKvm _ h)
  -- lean-x86: the O_DIRECT guard, on the same description on both sides.
  refine tfq_tf_bind ?_ fun _ => ?_
  · unfold gapOnDirectTransfer
    dsimp only
    repeat' tf_step
  refine tfq_ite _ (tfq_pure _ (fun _ h => fileDone_of_rows noKvm _ h)) ?_
  simp only [Read.FileTarget.Context.toTransfer,readRegularContext_lift]
  obtain ⟨opt,hopt⟩ : ∃ o, readRegularContext? K ⟨space,inode,md.kind,buffer.toNat,count.toNat,offset⟩ = o :=
    ⟨_,rfl⟩
  simp only [hopt]
  cases opt with
  | none =>
    simp only [Option.map_none,Option.any_none,Bool.false_eq_true,↓reduceIte]
    refine tfq_tf_bind (tf_checkUserAccess _ _ _) fun _ => ?_
    refine tfq_readTransferChoice_bind (opt := none) _ _ fun a => ?_
    cases a
    · exact tfq_effect_failed noKvm _ _ _
    · refine tfq_effect_transferred noKvm rowsK _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> rfl
    · refine tfq_effect_stopped noKvm rowsK _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> rfl
  | some r =>
    simp only [Option.map_some,Option.any_some,liftReg_destinationFollowsSource]
    refine tfq_ite _ (tfq_throw _) ?_
    refine tfq_tf_bind (tf_checkUserAccess _ _ _) fun _ => ?_
    refine tfq_readTransferChoice_bind (opt := some r) _ _ fun a => ?_
    cases a
    · exact tfq_effect_failed noKvm _ _ _
    · refine tfq_effect_transferred noKvm rowsK _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> rfl
    · refine tfq_effect_stopped noKvm rowsK _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> rfl

/-- `read` on a regular file after the descriptor lookup. -/
def fileReadTail {K : KernelData} {table : FileTable} (d : DescriptorContext K table) (space : AddressSpace)
    (buffer count : BitVec 64) : SysM Outcome :=
  if d.openFile.Readable then
    if AddressSpace.isUserRange buffer.toNat count.toNat = true then Read.executeFile d space buffer count
    else pure (.returns Errno.EFAULT.result)
  else pure (.returns Errno.EBADF.result)

theorem checkRead_file_bind {K : KernelData} {table : FileTable} (d : DescriptorContext K table) {inode : FileId}
    (target : d.openFile.target = .file inode) (space : AddressSpace) (buffer count : BitVec 64)
    (g : Except (BitVec 64) (ReadBuffer d buffer.toNat count.toNat) → SysM Outcome)
    (gErr : ∀ r, g (.error r) = pure (.returns r))
    (gOk : ∀ a, g (.ok a) = FileOperations.read d space buffer count a) :
    checkRead "read" d buffer.toNat count.toNat >>= g = fileReadTail d space buffer count := by
  rcases d with ⟨fd, entry, ⟨tgt, offset, status⟩, slot, opened⟩
  dsimp only at target
  subst target
  unfold checkRead transferSupport fileReadTail
  by_cases r : OpenFile.Readable ⟨.file inode, offset, status⟩
  · by_cases u : AddressSpace.isUserRange buffer.toNat count.toNat = true
    · simp only [OpenFile.readable?, r, dite_true, u, ite_true, OpenTarget.properties, pure_bind, gOk]
      rfl
    · simp only [OpenFile.readable?, r, dite_true, u, dite_false, ite_true, Bool.false_eq_true, ite_false,
        OpenTarget.properties, pure_bind, gErr]
  · simp only [OpenFile.readable?, r, dite_false, ite_false, pure_bind, gErr]

theorem tfq_checkRead_file (k0 K : KernelData) (noKvm : NoKvm k0) (rowsK : Rows k0 K) {table : FileTable}
    {fd : Nat} {entry : DescriptorEntry} {offset : Nat} {status : BitVec 32} {inode : FileId}
    (slot : table.descriptors.get? fd = some entry)
    (openedJ : ({K with sockets := S} : KernelData).openFiles.openFiles.get? entry.openFileId =
      some ⟨.file inode,offset,status⟩)
    (openedS : K.openFiles.openFiles.get? entry.openFileId = some ⟨.file inode,offset,status⟩)
    (space : AddressSpace) (buffer count : BitVec 64)
    (gJ : Except (BitVec 64) (ReadBuffer (⟨fd,entry,⟨.file inode,offset,status⟩,slot,openedJ⟩ :
      DescriptorContext ({K with sockets := S} : KernelData) table) buffer.toNat count.toNat) → SysM Outcome)
    (gS : Except (BitVec 64) (ReadBuffer (⟨fd,entry,⟨.file inode,offset,status⟩,slot,openedS⟩ :
      DescriptorContext K table) buffer.toNat count.toNat) → SysM Outcome)
    (gJErr : ∀ r, gJ (.error r) = pure (.returns r)) (gJOk : ∀ a, gJ (.ok a) = FileOperations.read _ space buffer count a)
    (gSErr : ∀ r, gS (.error r) = pure (.returns r)) (gSOk : ∀ a, gS (.ok a) = FileOperations.read _ space buffer count a) :
    TFQ (Rows k0) (FileDone k0) S (checkRead "read" _ buffer.toNat count.toNat >>= gJ)
      (checkRead "read" _ buffer.toNat count.toNat >>= gS) := by
  rw [checkRead_file_bind _ rfl space buffer count gJ gJErr gJOk,
    checkRead_file_bind _ rfl space buffer count gS gSErr gSOk]
  unfold fileReadTail
  refine tfq_ite _ (tfq_ite _ ?_ (tfq_pure _ fun _ h => fileDone_of_rows noKvm _ h))
    (tfq_pure _ fun _ h => fileDone_of_rows noKvm _ h)
  exact tfq_readExecuteFile k0 K noKvm rowsK fd entry offset status inode slot openedJ openedS space buffer count

theorem tfq_readExecute_file (k0 : KernelData) (noKvm : NoKvm k0) {table : FileTable} {entry : DescriptorEntry}
    {file : OpenFile} {inode : FileId} (args : Read.Arguments) (files : k0.currentFileTable? = some table)
    (slot : table.descriptors.get? args.descriptor.toNat = some entry)
    (opened : k0.openFiles.openFiles.get? entry.openFileId = some file) (target : file.target = .file inode) :
    TFQ (Rows k0) (FileDone k0) S (Read.execute args) (Read.execute args) := by
  obtain ⟨tgt,offset,status⟩ := file
  dsimp only at target
  subst target
  unfold Read.execute
  refine tfq_get_bind fun c held => ?_
  dsimp only
  refine tfq_getFileTable_bind (fun k h => (Rows.currentFileTable h).trans files) ?_
  refine tfq_tf_bind tf_getAddressSpace fun space => ?_
  have openedS : c.kernel.openFiles.openFiles.get? entry.openFileId = some ⟨.file inode,offset,status⟩ := by
    rw [held.2.2.2.1]; exact opened
  refine tfq_descriptorContext_bind (kj := (lift S c).kernel) slot openedS openedS ?_
  dsimp only
  refine tfq_checkRead_file (S := S) k0 c.kernel noKvm held slot openedS openedS space _ _ _ _ ?_ ?_ ?_ ?_ <;>
    exact fun _ => rfl

/-! ## Driver release and the handler runner after a file read -/

theorem tf_releaseUnheld_file (k0 : KernelData) (v : BitVec 64) (sp : AddressSpaceId) :
    TF (FileDone k0 (.returns v)) S (Driver.releaseUnheld sp) (Driver.releaseUnheld sp) := by
  intro c held
  have ref : c.kernel.allKvmReferenced = true := NoKvm.allKvmReferenced held.2.2.2
  have runS := releaseUnheld_run_of_allKvmReferenced sp c ref
  have runJ := releaseUnheld_run_of_allKvmReferenced sp (lift S c) ref
  refine ⟨?_,fun x c' ran => ?_⟩
  · show Kvm.releaseUnheld sp (lift S c) = (Kvm.releaseUnheld sp c).map (liftPair S)
    rw [runS,runJ]; rfl
  · change Kvm.releaseUnheld sp c = _ at ran
    rw [runS] at ran
    cases ran
    exact held

theorem tfq_release_file (k0 : KernelData) {body : SysM Outcome}
    (h : TFQ (Rows k0) (FileDone k0) S body body) :
    TFQ (Rows k0) (Finish k0) S (withDriverReleaseOnReturn body) (withDriverReleaseOnReturn body) := by
  unfold withDriverReleaseOnReturn
  refine tfq_bind h fun o => ?_
  cases o
  case returns v =>
    change TFQ (FileDone k0 (.returns v)) (Finish k0) S _ _
    repeat' first
      | exact tfq_pure _ (fun _ h => ⟨h.2.1,h.2.2.1⟩)
      | ((refine tfq_tf_bind ?_ (fun _ => ?_)); · repeat' first | exact tf_releaseUnheld_file k0 v _ | tf_step)
      | split
      | dsimp only
  all_goals exact fun _ h => absurd h.1 (by rintro ⟨_,⟨⟩⟩)

theorem execute_read_file {S : SocketTable} (k0 : KernelData) (noKvm : NoKvm k0)
    {table : FileTable} {entry : DescriptorEntry} {file : OpenFile} {inode : FileId} (raw : RawArguments)
    (files : k0.currentFileTable? = some table)
    (slot : table.descriptors.get? (raw.arg1.setWidth 32).toNat = some entry)
    (opened : k0.openFiles.openFiles.get? entry.openFileId = some file) (target : file.target = .file inode)
    (answers : List Answer) (cpu : CpuInfo) :
    Syscalls.execute {k0 with sockets := S} Read.number raw answers cpu =
      (Syscalls.execute k0 Read.number raw answers cpu).map (liftResult S) ∧
    ∀ r, Syscalls.execute k0 Read.number raw answers cpu = .ok r → Finish k0 r.outcome r.kernel := by
  have wrap : ∀ k, Syscalls.execute k Read.number raw answers cpu =
      runOutcome k answers (withDriverReleaseOnReturn (growingStacks (Read.execute (Read.Arguments.decode raw)))) cpu :=
    fun _ => rfl
  rw [wrap,wrap]
  exact runOutcome_lift (tfq_release_file k0 (tfq_growingStacks
    (fun k _ _ _ _ _ held => held.trans (grow_rows _ _ _ _ _ _))
    (tfq_readExecute_file k0 noKvm _ files slot opened target))) (Rows.refl k0) answers cpu

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.NetworkReadNet
