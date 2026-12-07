import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.NetworkReadPipe

/-! The read and readv handlers on the engine's stdin pipe, through the stack retries, the driver
release and `runOutcome`, with the socket table replaced. -/

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.NetworkReadNet
open LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files LinuxUserProofs LinuxUserProofs.VM

variable {F : KernelData → Prop} {S : SocketTable}

/-! ## The descriptor checks on a pipe end -/

/-- `read` on a pipe end after the descriptor lookup. -/
def pipeReadTail (file : OpenFile) (fid : OpenFileId) (p : PipeId) (buffer count : BitVec 64) : SysM Outcome :=
  if file.Readable then
    if AddressSpace.isUserRange buffer.toNat count.toNat = true then Pipe.read fid file p buffer count
    else pure (.returns Errno.EFAULT.result)
  else pure (.returns Errno.EBADF.result)

theorem checkRead_pipe_bind {K : KernelData} {table : FileTable} (d : DescriptorContext K table) {p : PipeId}
    (target : d.openFile.target = .pipe p) (space : AddressSpace) (buffer count : BitVec 64)
    (g : Except (BitVec 64) (ReadBuffer d buffer.toNat count.toNat) → SysM Outcome)
    (gErr : ∀ r, g (.error r) = pure (.returns r))
    (gOk : ∀ a, g (.ok a) = FileOperations.read d space buffer count a) :
    checkRead "read" d buffer.toNat count.toNat >>= g = pipeReadTail d.openFile d.entry.openFileId p buffer count := by
  rcases d with ⟨fd, entry, ⟨tgt, offset, status⟩, slot, opened⟩
  dsimp only at target
  subst target
  unfold checkRead transferSupport pipeReadTail
  by_cases r : OpenFile.Readable ⟨.pipe p, offset, status⟩
  · by_cases u : AddressSpace.isUserRange buffer.toNat count.toNat = true
    · simp only [OpenFile.readable?, r, dite_true, u, ite_true, OpenTarget.properties, pure_bind, gOk]
      rfl
    · simp only [OpenFile.readable?, r, dite_true, u, dite_false, ite_true, Bool.false_eq_true, ite_false,
        OpenTarget.properties, pure_bind, gErr]
  · simp only [OpenFile.readable?, r, dite_false, ite_false, pure_bind, gErr]

/-- `readv` on a pipe end after the descriptor lookup. -/
def pipeReadvTail (file : OpenFile) (fid : OpenFileId) (p : PipeId) (vector : BitVec 64) (count : BitVec 32) :
    SysM Outcome :=
  if file.Readable then Pipe.vector fid file p vector count false
  else pure (.returns Errno.EBADF.result)

theorem checkReadVector_pipe_bind {K : KernelData} {table : FileTable} (d : DescriptorContext K table) {p : PipeId}
    (target : d.openFile.target = .pipe p) (space : AddressSpace) (vector : BitVec 64) (count : BitVec 32)
    (g : Except (BitVec 64) (ReadAccess d) → SysM Outcome)
    (gErr : ∀ r, g (.error r) = pure (.returns r))
    (gOk : ∀ a, g (.ok a) = FileOperations.readv d space vector count) :
    checkReadVector "readv" d >>= g = pipeReadvTail d.openFile d.entry.openFileId p vector count := by
  rcases d with ⟨fd, entry, ⟨tgt, offset, status⟩, slot, opened⟩
  dsimp only at target
  subst target
  unfold checkReadVector transferSupport pipeReadvTail
  by_cases r : OpenFile.Readable ⟨.pipe p, offset, status⟩
  · simp only [OpenFile.readable?, r, dite_true, ite_true, OpenTarget.properties, pure_bind, gOk]
    rfl
  · simp only [OpenFile.readable?, r, dite_false, ite_false, pure_bind, gErr]

theorem tfq_pipeReadTail (k0 : KernelData) (plain : Plain k0) (file : OpenFile) (fid : OpenFileId) (p : PipeId)
    (buffer count : BitVec 64) :
    TFQ (Rows k0) (Done k0) S (pipeReadTail file fid p buffer count) (pipeReadTail file fid p buffer count) := by
  unfold pipeReadTail
  repeat' first
    | with_reducible exact tfq_pipeRead k0 plain _ _ _ _ _
    | tfq_step k0 plain

theorem tfq_pipeReadvTail (k0 : KernelData) (plain : Plain k0) (file : OpenFile) (fid : OpenFileId) (p : PipeId)
    (vector : BitVec 64) (count : BitVec 32) :
    TFQ (Rows k0) (Done k0) S (pipeReadvTail file fid p vector count) (pipeReadvTail file fid p vector count) := by
  unfold pipeReadvTail
  repeat' first
    | with_reducible exact tfq_pipeVector k0 plain _ _ _ _ _
    | tfq_step k0 plain

theorem tfq_checkRead_pipe (k0 : KernelData) (plain : Plain k0) {kj ks : KernelData} {table : FileTable}
    (dJ : DescriptorContext kj table) (dS : DescriptorContext ks table) (file : OpenFile) (fid : OpenFileId)
    {p : PipeId} (hJ : dJ.openFile = file) (hS : dS.openFile = file) (eJ : dJ.entry.openFileId = fid)
    (eS : dS.entry.openFileId = fid) (target : file.target = .pipe p) (space : AddressSpace)
    (buffer count : BitVec 64)
    (gJ : Except (BitVec 64) (ReadBuffer dJ buffer.toNat count.toNat) → SysM Outcome)
    (gS : Except (BitVec 64) (ReadBuffer dS buffer.toNat count.toNat) → SysM Outcome)
    (gJErr : ∀ r, gJ (.error r) = pure (.returns r)) (gJOk : ∀ a, gJ (.ok a) = FileOperations.read dJ space buffer count a)
    (gSErr : ∀ r, gS (.error r) = pure (.returns r)) (gSOk : ∀ a, gS (.ok a) = FileOperations.read dS space buffer count a) :
    TFQ (Rows k0) (Done k0) S (checkRead "read" dJ buffer.toNat count.toNat >>= gJ)
      (checkRead "read" dS buffer.toNat count.toNat >>= gS) := by
  rw [checkRead_pipe_bind dJ (by rw [hJ]; exact target) space buffer count gJ gJErr gJOk,
    checkRead_pipe_bind dS (by rw [hS]; exact target) space buffer count gS gSErr gSOk, hJ, hS, eJ, eS]
  exact tfq_pipeReadTail k0 plain _ _ _ _ _

theorem tfq_checkReadVector_pipe (k0 : KernelData) (plain : Plain k0) {kj ks : KernelData} {table : FileTable}
    (dJ : DescriptorContext kj table) (dS : DescriptorContext ks table) (file : OpenFile) (fid : OpenFileId)
    {p : PipeId} (hJ : dJ.openFile = file) (hS : dS.openFile = file) (eJ : dJ.entry.openFileId = fid)
    (eS : dS.entry.openFileId = fid) (target : file.target = .pipe p) (space : AddressSpace)
    (vector : BitVec 64) (count : BitVec 32)
    (gJ : Except (BitVec 64) (ReadAccess dJ) → SysM Outcome) (gS : Except (BitVec 64) (ReadAccess dS) → SysM Outcome)
    (gJErr : ∀ r, gJ (.error r) = pure (.returns r)) (gJOk : ∀ a, gJ (.ok a) = FileOperations.readv dJ space vector count)
    (gSErr : ∀ r, gS (.error r) = pure (.returns r)) (gSOk : ∀ a, gS (.ok a) = FileOperations.readv dS space vector count) :
    TFQ (Rows k0) (Done k0) S (checkReadVector "readv" dJ >>= gJ) (checkReadVector "readv" dS >>= gS) := by
  rw [checkReadVector_pipe_bind dJ (by rw [hJ]; exact target) space vector count gJ gJErr gJOk,
    checkReadVector_pipe_bind dS (by rw [hS]; exact target) space vector count gS gSErr gSOk, hJ, hS, eJ, eS]
  exact tfq_pipeReadvTail k0 plain _ _ _ _ _

/-! ## The handler prefix -/

theorem Rows.currentFileTable {k0 k : KernelData} (h : Rows k0 k) : k.currentFileTable? = k0.currentFileTable? := by
  have tasks : k.task? = k0.task? := funext fun id => by simp only [KernelData.task?,h.2.1]
  simp only [KernelData.currentFileTable?,KernelData.currentTask?,KernelData.fileTable?,h.1,h.2.2.1,tasks]

theorem tfq_getFileTable_bind {β : Type} {Q : β → KernelData → Prop} {table : FileTable}
    {fj fs : FileTable → SysM β} (files : ∀ k, F k → k.currentFileTable? = some table)
    (next : TFQ F Q S (fj table) (fs table)) : TFQ F Q S (getFileTable >>= fj) (getFileTable >>= fs) := by
  intro c held
  have atS : getFileTable.run c = .ok (table,c) := by
    simp only [getFileTable,StateT.run_bind,StateT.run_get,pure_bind,files _ held]; rfl
  have atJ : getFileTable.run (lift S c) = .ok (table,lift S c) := by
    simp only [getFileTable,StateT.run_bind,StateT.run_get,pure_bind]
    rw [show (lift S c).kernel.currentFileTable? = c.kernel.currentFileTable? from rfl,files _ held]; rfl
  rw [StateT.run_bind,StateT.run_bind,atS,atJ]
  exact next c held

theorem tfq_descriptorContext_bind {β : Type} {Q : β → KernelData → Prop} {kj ks : KernelData} {table : FileTable}
    {fd : Nat} {entry : DescriptorEntry} {file : OpenFile} (slot : table.descriptors.get? fd = some entry)
    (openedJ : kj.openFiles.openFiles.get? entry.openFileId = some file)
    (openedS : ks.openFiles.openFiles.get? entry.openFileId = some file)
    {fj : Option (DescriptorContext kj table) → SysM β} {fs : Option (DescriptorContext ks table) → SysM β}
    (next : TFQ F Q S (fj (some ⟨fd,entry,file,slot,openedJ⟩)) (fs (some ⟨fd,entry,file,slot,openedS⟩))) :
    TFQ F Q S (descriptorContext? kj table fd >>= fj) (descriptorContext? ks table fd >>= fs) := by
  intro c held
  rw [StateT.run_bind,StateT.run_bind,descriptorContext_run kj table fd entry file (lift S c) slot openedJ,
    descriptorContext_run ks table fd entry file c slot openedS]
  exact next c held

theorem tfq_readExecute_pipe (k0 : KernelData) (plain : Plain k0) {table : FileTable} {entry : DescriptorEntry}
    {file : OpenFile} {p : PipeId} (args : Read.Arguments) (files : k0.currentFileTable? = some table)
    (slot : table.descriptors.get? args.descriptor.toNat = some entry)
    (opened : k0.openFiles.openFiles.get? entry.openFileId = some file) (target : file.target = .pipe p) :
    TFQ (Rows k0) (Done k0) S (Read.execute args) (Read.execute args) := by
  unfold Read.execute
  refine tfq_get_bind fun c held => ?_
  dsimp only
  refine tfq_getFileTable_bind (fun k h => (Rows.currentFileTable h).trans files) ?_
  refine tfq_tf_bind tf_getAddressSpace fun space => ?_
  have openedS : c.kernel.openFiles.openFiles.get? entry.openFileId = some file := by rw [held.2.2.2.1]; exact opened
  refine tfq_descriptorContext_bind (kj := (lift S c).kernel) slot openedS openedS ?_
  dsimp only
  exact tfq_checkRead_pipe k0 plain _ _ file entry.openFileId rfl rfl rfl rfl target space _ _ _ _
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

theorem tfq_readvExecute_pipe (k0 : KernelData) (plain : Plain k0) {table : FileTable} {entry : DescriptorEntry}
    {file : OpenFile} {p : PipeId} (args : Readv.Arguments) (files : k0.currentFileTable? = some table)
    (slot : table.descriptors.get? args.descriptor.toNat = some entry)
    (opened : k0.openFiles.openFiles.get? entry.openFileId = some file) (target : file.target = .pipe p) :
    TFQ (Rows k0) (Done k0) S (Readv.execute args) (Readv.execute args) := by
  unfold Readv.execute
  refine tfq_get_bind fun c held => ?_
  dsimp only
  refine tfq_getFileTable_bind (fun k h => (Rows.currentFileTable h).trans files) ?_
  refine tfq_tf_bind tf_getAddressSpace fun space => ?_
  have openedS : c.kernel.openFiles.openFiles.get? entry.openFileId = some file := by rw [held.2.2.2.1]; exact opened
  refine tfq_descriptorContext_bind (kj := (lift S c).kernel) slot openedS openedS ?_
  dsimp only
  exact tfq_checkReadVector_pipe k0 plain _ _ file entry.openFileId rfl rfl rfl rfl target space _ _ _ _
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

/-! ## Stack retries, driver release and the handler runner -/

private abbrev readRounds {α : Type} :=
  (privconst% LinuxUser.Syscalls.Monad LinuxUser.Syscalls.growingStacksFrom) (α := α)

private theorem readRound_succ {α : Type} (body : SysM α) (ctx : Context) (fuel : Nat)
    (k : KernelData) (answers : List Answer) :
    readRounds body ctx (fuel + 1) k answers =
      match body.run {ctx with kernel := k,answers,failedGrowths := some []} with
      | .error (.input (.grewStack space start count remaining)) =>
        let id : AddressSpaceId := ⟨space⟩
        match k.mappingAt? id ((start + count) * BackingStore.pageSize) with
        | some stack => readRounds body ctx fuel (StackGrowth.grow k id start count stack.permissions stack.kind)
            (answers.eraseIdx (answers.length - remaining - 1))
        | none => .error (.gap "a stack growth under a copy that the call's own effects moved")
      | .ok (value,after) => .ok (value,{after with failedGrowths := ctx.failedGrowths})
      | .error stop => .error stop := rfl

theorem tfq_growingStacks {α : Type} {Q : α → KernelData → Prop} {body : SysM α}
    (grows : ∀ k sid start count p kind, F k → F (StackGrowth.grow k sid start count p kind))
    (h : TFQ F Q S body body) : TFQ F Q S (growingStacks body) (growingStacks body) := by
  intro c held
  have go : ∀ n (k : KernelData) (answers : List Answer), F k →
      readRounds body (lift S c) n {k with sockets := S} answers = (readRounds body c n k answers).map (liftPair S) ∧
      ∀ x c', readRounds body c n k answers = .ok (x,c') → Q x c'.kernel := by
    intro n
    induction n with
    | zero => intro k answers _; exact ⟨rfl,fun _ _ ran => by cases ran⟩
    | succ n ih =>
      intro k answers hk
      obtain ⟨eq,keep⟩ := h {c with kernel := k,answers,failedGrowths := some []} hk
      have eq' : body.run {lift S c with kernel := {k with sockets := S},answers,failedGrowths := some []} =
          (body.run {c with kernel := k,answers,failedGrowths := some []}).map (liftPair S) := eq
      rw [readRound_succ,readRound_succ,eq']
      cases ran : body.run {c with kernel := k,answers,failedGrowths := some []} with
      | ok p =>
        obtain ⟨v,after⟩ := p
        exact ⟨rfl,fun x c' fin => by cases fin; exact keep v after ran⟩
      | error e =>
        have mapped : ∀ (sp : Nat) a, ({k with sockets := S} : KernelData).mappingAt? ⟨sp⟩ a = k.mappingAt? ⟨sp⟩ a :=
          fun _ _ => rfl
        rw [show Except.map (liftPair S) (Except.error e : Except Stop (α × Context)) = .error e from rfl]
        split
        · rename_i space start count remaining _
          simp only [mapped]
          cases hmap : k.mappingAt? ⟨space⟩ ((start + count) * BackingStore.pageSize) with
          | none => exact ⟨rfl,fun _ _ fin => by cases fin⟩
          | some stack =>
            try dsimp only
            rw [grow_lift]
            exact ih _ _ (grows _ _ _ _ _ _ hk)
        · rename_i heq; cases heq
        · exact ⟨rfl,fun _ _ fin => by cases fin⟩
  exact go _ _ _ held

theorem tf_releaseUnheld (k0 : KernelData) (noKvm : NoKvm k0) (sp : AddressSpaceId) :
    TF (Rows k0) S (Driver.releaseUnheld sp) (Driver.releaseUnheld sp) := by
  intro c held
  have ref : c.kernel.allKvmReferenced = true :=
    NoKvm.allKvmReferenced ⟨fun id f found => noKvm.files id f (by rw [← held.2.2.2.1]; exact found),
      by rw [held.2.2.2.2]; exact noKvm.vms⟩
  have runS := releaseUnheld_run_of_allKvmReferenced sp c ref
  have runJ := releaseUnheld_run_of_allKvmReferenced sp (lift S c) ref
  refine ⟨?_,fun x c' ran => ?_⟩
  · show Kvm.releaseUnheld sp (lift S c) = (Kvm.releaseUnheld sp c).map (liftPair S)
    rw [runS,runJ]; rfl
  · change Kvm.releaseUnheld sp c = _ at ran
    rw [runS] at ran
    cases ran
    exact held

theorem tfq_release (k0 : KernelData) (noKvm : NoKvm k0) {body : SysM Outcome}
    (h : TFQ (Rows k0) (Done k0) S body body) :
    TFQ (Rows k0) (Done k0) S (withDriverReleaseOnReturn body) (withDriverReleaseOnReturn body) := by
  unfold withDriverReleaseOnReturn
  refine tfq_bind h fun o => ?_
  cases o
  case returns v =>
    change TFQ (Rows k0) (Done k0) S _ _
    repeat' first
      | exact tfq_pure _ (fun _ h => h)
      | ((refine tfq_tf_bind ?_ (fun _ => ?_)); · repeat' first | exact tf_releaseUnheld k0 noKvm _ | tf_step)
      | split
      | dsimp only
  case blocked =>
    change TFQ (Parked k0) (Done k0) S _ _
    repeat' first
      | exact tfq_pure _ (fun _ h => h)
      | split
      | dsimp only
      | simp only [Bool.false_eq_true,↓reduceIte]
  all_goals exact fun _ h => False.elim h

theorem runOutcome_lift {Q : Outcome → KernelData → Prop} {body : SysM Outcome} (h : TFQ F Q S body body)
    {k : KernelData} (hk : F k) (answers : List Answer) (cpu : CpuInfo) :
    runOutcome {k with sockets := S} answers body cpu =
      (runOutcome k answers body cpu).map (fun r => {r with kernel := {r.kernel with sockets := S}}) ∧
    ∀ r, runOutcome k answers body cpu = .ok r → Q r.outcome r.kernel := by
  obtain ⟨eq,keep⟩ := h ⟨k,answers,[],none,cpu⟩ hk
  have eq' : body.run ⟨{k with sockets := S},answers,[],none,cpu⟩ =
      (body.run ⟨k,answers,[],none,cpu⟩).map (liftPair S) := eq
  unfold runOutcome
  simp only [bind,Except.bind,StateT.run] at eq' ⊢
  rw [eq']
  cases ran : body ⟨k,answers,[],none,cpu⟩ with
  | error e => exact ⟨rfl,fun _ fin => by cases fin⟩
  | ok p =>
    obtain ⟨o,after⟩ := p
    have kept := keep o after ran
    dsimp only [Except.map,liftPair,lift]
    by_cases empty : after.answers.isEmpty = true
    · simp only [empty,Bool.not_true,Bool.false_eq_true,↓reduceIte]
      exact ⟨rfl,fun r fin => by cases fin; exact kept⟩
    · simp only [empty,Bool.not_false,↓reduceIte]
      exact ⟨rfl,fun r fin => by cases fin⟩

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.NetworkReadNet
