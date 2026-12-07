import ProvableZdr.Llama2c.Musl.Stdio.ReadFileDelivery
import ProvableZdr.Llama2c.Musl.Stdio.ReadFileVM

namespace ProvableZdr.Llama2c.Musl.Stdio.ReadFileScalar
open X86 X86Proofs LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files LinuxUserProofs LinuxUserProofs.VM Img
open ReadFileVector ReadRequest

abbrev context {c k} (f : File c k) (buf : Ptr) (sp : AddressSpace) : Read.FileTarget.Context k f.table :=
  { f.file with
    space := sp
    buffer := buf.toNat
    request := 1024
    readable := f.readable
    rangeValid := by
      exact Nat.le_trans (Nat.add_le_add_left (Nat.le_add_left 1024 (directLength c)) _) f.valid }

def regular {c k buf sp size pages} (f : File c k)
    (known : k.fileSystem.contents.get? f.file.file = some (.known size pages)) :
    ReadRegularContext k (context f buf sp).toTransfer :=
  {size,pages,regular := f.regular,contentsPresent := known,bound := _,bound_eq := rfl}

private theorem writable {k sp buf} (w : Destination k sp buf 1024) {n} (fits : n ≤ 1024) :
    sp.accessiblePrefix k.backing .write buf.toNat n = n := by
  have sub := w.writable.sub (b:=buf) (k:=n) (Nat.le_refl _) (Nat.add_le_add_left fits _)
  have view : Memory.space k = sp := congrArg (fun o : Option AddressSpace => o.getD {}) w.selected
  have full := accessiblePrefix_of_accessible k buf n .Memory_Write (.inr rfl) sub.2.1 sub.1
    (fun a p off h => w.allocated a p off (view ▸ h))
  change (Memory.space k).accessiblePrefix k.backing .write buf.toNat n = n at full
  exact view ▸ full

theorem access {k sp buf} (w : Destination k sp buf 1024) {n} (fits : n ≤ 1024) : AccessOk k .write buf.toNat n :=
  AccessOk.of_full w.selected (writable w fits)

private theorem prefixAllocated {k sp buf} (w : Destination k sp buf 1024) :
    WritablePrefixAllocated k buf.toNat 1024 := by
  intro space selected m bound _
  obtain rfl := Option.some.inj (w.selected.symm.trans selected)
  exact writable w bound

def Effect {c k} (f : File c k) (buf : Ptr) (sp : AddressSpace) (v : Ptr) (out : KernelData) : Prop :=
  ∃ choice : Read.FileTarget.Choice k (context f buf sp),
    (Read.effect k (.file (context f buf sp)) choice).run ⟨k,[],[],some [],profileCpu⟩ = .ok (v,⟨out,[],[],some [],profileCpu⟩)

/-- The regular-file context the read computes is the one given (the library's private
`selected_regular`). -/
private theorem selectedRegular {k : KernelData} {context : ReadTransferContext}
    (regular : ReadRegularContext k context) : readRegularContext? k context = some regular := by
  rcases regular with ⟨size, pages, kind, contents, bound, boundEq⟩
  subst bound
  unfold readRegularContext?
  split
  · split
    · rename_i size' pages' found
      rw [contents] at found
      cases found
      rfl
    · rename_i _ found
      rw [contents] at found
      cases found
    · rename_i found
      rw [contents] at found
      cases found
  all_goals rename_i impossible
  all_goals exact False.elim (by rw [kind] at impossible; cases impossible)

/-- `read` of a regular file that passes the direct-I/O guard is its choice, then its effect: the
library's `read_dispatch` with the guard of `read_regular_every_of_direct_guard` in place of
`O_DIRECT` clear, which the tmpfs files here pass whatever their flags. -/
private theorem readDispatch {growths : Option (List (AddressSpaceId × Nat))} {cpu : CpuInfo}
    (k : KernelData) (args : Read.Arguments) (answers : List Answer)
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
    (separate : regular.destinationFollowsSource = false)
    (access : AccessOk k .write c.buffer
      (transferBound c.request (regular.size - c.openFile.offset) c.request)) :
    (Read.execute args).run ⟨k, answers, [], growths, cpu⟩ =
      ((do
        let choice ← readTransferChoice "read" .current k c.toTransfer (some regular)
        Outcome.returns <$> Read.effect k (.file c) choice) : SysM Outcome).run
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
  have past := checkUserAccess_run_of_ok (growths := growths) (cpu := cpu)
    k .write c.buffer _ answers access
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
  have contextEq : ({ toFileContext := c.toFileContext, space := c.space, buffer := args.buffer.toNat,
                       request := args.count.toNat, readable := c.readable, rangeValid := valid.down } :
        Read.FileTarget.Context k table) = c := by
    cases c
    simp_all
  rw [contextEq]
  simp only [gapOnDirectTransfer, kind, direct, reduceBEq, Bool.true_and,
    Bool.false_eq_true, ↓reduceIte, pure_bind, selectedRegular regular, Option.any_some, separate]
  change ((do
    let _ ← regular.checkDestination
    let choice ← readTransferChoice "read" .current k c.toTransfer (some regular)
    Outcome.returns <$> Read.effect k (.file c) choice) : SysM Outcome).run _ = _
  rw [StateT.run_bind]
  change (checkUserAccess .write c.buffer _).run _ >>= _ = _
  change (checkUserAccess .write c.buffer (transferBound c.toTransfer.request
    (regular.size - c.toTransfer.position) c.toTransfer.request)).run _ = _ at past
  rw [past]
  rfl

/-- The tmpfs files here pass `read`'s direct-I/O guard: tmpfs buffers direct I/O. -/
theorem buffered {c k} (f : File c k) (buf : Ptr) (sp : AddressSpace) :
    ((context f buf sp).openFile.hasFlag OpenFlags.O_DIRECT &&
      !(implementationOf (context f buf sp).metadata).any (·.buffersDirectIo)) = false := by
  have shmem : (FileSystemType.tmpfs.properties.implementation).any (·.buffersDirectIo) = true := rfl
  rw [show (context f buf sp).metadata = f.file.metadata from rfl]
  simp only [implementationOf, f.tmpfs, Option.bind_some, shmem, Bool.not_true, Bool.and_false]

/-- The answer `EIO` fails the scalar read before any transfer: the library's
`read_regular_failure_reply`, which asks for `O_DIRECT` clear, for the tmpfs files here. -/
theorem failureReply {c k buf sp size pages} (f : File c k) (w : Destination k sp buf 1024)
    (known : k.fileSystem.contents.get? f.file.file = some (.known size pages))
    (separate : (regular (buf:=buf) (sp:=sp) f known).destinationFollowsSource = false)
    (range : AddressSpace.isUserRange buf.toNat 1024 = true) (a : RawArguments)
    (fd : f.file.descriptor = (a.arg1.setWidth 32).toNat) (address : a.arg2 = buf) (count : a.arg3 = 1024)
    (noKvm : NoKvm k) (cpu : CpuInfo) :
    Syscalls.execute k Read.number a [.error Errno.EIO] cpu = .ok ⟨.returns Errno.EIO.result, k, []⟩ := by
  let ctx := context f buf sp
  let r := regular (buf:=buf) (sp:=sp) f known
  have access_ := access w (n:=transferBound 1024 (size-f.file.openFile.offset) 1024) (Nat.min_le_left ..)
  have modeled : reachesDevtmpfsFile f.file.metadata = false := by
    simp only [reachesDevtmpfsFile,f.regular,f.tmpfs]; rfl
  have dispatch := readDispatch (growths := some []) (cpu := cpu) k (Read.Arguments.decode a)
    [.error Errno.EIO] ctx r f.selected w.selected fd (by show buf.toNat = a.arg2.toNat; rw [address])
    (by show 1024 = a.arg3.toNat; rw [count]; rfl) range modeled
    (buffered f buf sp) separate access_
  have parsed : (readTransferChoice "read" .current k ctx.toTransfer (some r)).run
      ⟨k, [.error Errno.EIO], [], some [], cpu⟩ =
      .ok (.failedBeforeTransfer .io, ⟨k, [], [], some [], cpu⟩) := by
    simp [readTransferChoice, readAnswer, StateT.run, bind, StateT.bind, get,
      getThe, MonadStateOf.get, StateT.get, set, StateT.set, MonadStateOf.set,
      pure, StateT.pure, Except.pure, Except.bind, ReadError.ofErrno?, Errno.EIO, Errno.EFAULT, Errno.ENOMEM,
      show (ReadError.io != ReadError.io) = false from rfl,
      show (ReadError.io == ReadError.copyFault) = false from rfl]
  have ran : (Read.execute (Read.Arguments.decode a)).run
      ⟨k, [.error Errno.EIO], [], some [], cpu⟩ =
      .ok (.returns Errno.EIO.result, ⟨k, [], [], some [], cpu⟩) := by
    rw [dispatch, StateT.run_bind, parsed]
    rfl
  have present : k.currentTask?.isSome = true := by
    have selected := w.selected
    cases found : k.currentTask? with
    | none => simp [KernelData.currentSpace?, found] at selected
    | some task => rfl
  exact runOutcome_release_rest k k [.error Errno.EIO] [] _ _
    (growingStacks_run_ok _ ⟨k, [.error Errno.EIO], [], none, cpu⟩ _ _ ran)
    noKvm.allKvmReferenced present

/-- At the scalar SYS_read site a one-byte musl request goes to the
regular file for up to 1,024 bytes in the FILE buffer. This includes
the complete syscall dispatcher for every supplied oracle list. -/
theorem everyReply {c k buf sp size pages} (f : File c k) (w : Destination k sp buf 1024)
    (known : k.fileSystem.contents.get? f.file.file = some (.known size pages))
    (separate : (regular (buf:=buf) (sp:=sp) f known).destinationFollowsSource = false)
    (range : AddressSpace.isUserRange buf.toNat 1024 = true) (a : RawArguments)
    (fd : f.file.descriptor = (a.arg1.setWidth 32).toNat) (address : a.arg2 = buf) (count : a.arg3 = 1024)
    (noKvm : NoKvm k) (answers : List Answer) :
    (∃ err, Syscalls.execute k 0 a answers profileCpu = .error (.input err)) ∨
    ∃ v out, Effect f buf sp v out ∧ Syscalls.execute k 0 a answers profileCpu = .ok ⟨.returns v,out,[]⟩ := by
  have access_ := access w (n:=transferBound 1024 (size-f.file.openFile.offset) 1024) (Nat.min_le_left ..)
  have modeled : reachesDevtmpfsFile f.file.metadata = false := by
    simp only [reachesDevtmpfsFile,f.regular,f.tmpfs]; rfl
  rcases read_regular_every_of_direct_guard (cpu:=profileCpu) k a answers (context f buf sp) (regular f known)
    f.selected w.selected fd (by rw [address]) (by rw [count]; rfl) range modeled (buffered f buf sp) separate access_ w.nofile
    (prefixAllocated w) noKvm with reject|accepted
  · exact .inl reject
  · obtain ⟨ch,v,out,_,rfl,_,effect,ran⟩ := accepted
    exact .inr ⟨v,out,⟨ch,effect⟩,ran⟩

theorem memory {c k sp buf v out} (f : File c k) (w : Destination k sp buf 1024)
    (apart : CodeApart k code sp buf.toNat 1024) (effect : Effect f buf sp v out) :
    (out.current=k.current ∧ out.tasks=k.tasks ∧ out.spaces=k.spaces ∧ CodeKept k out code) ∧ out.processes=k.processes := by
  obtain ⟨choice,ran⟩ := effect
  exact read_regular_effect_kept k (context f buf sp) choice w.selected w.nofile apart ran

theorem source {c k sp buf size pages n} (f : File c k)
    (r : ReadRegularContext k (context f buf sp).toTransfer) (bounded : n ≤ r.bound)
    (known : k.fileSystem.contents.get? f.file.file = some (.known size pages)) :
    readTransferBytes k r n = fileSlice k.backing pages f.file.openFile.offset n ∧
    n ≤ 1024 ∧ n ≤ size-f.file.openFile.offset ∧ r.size = size := by
  have present := r.contentsPresent
  change k.fileSystem.contents.get? f.file.file = some (.known _ _) at present
  obtain ⟨sz,ps⟩ := FileContents.known.inj (Option.some.inj (present.symm.trans known))
  rw [r.bound_eq] at bounded
  change n ≤ min 1024 (min maxRwCount (min (r.size-f.file.openFile.offset) _)) at bounded
  have avail : n ≤ r.size-f.file.openFile.offset := by omega
  refine ⟨?_,by omega,sz ▸ avail,sz⟩
  simp only [readTransferBytes,FileContents.read,Option.getD_some,fileSlice]
  change (List.range (min n (r.size-f.file.openFile.offset))).map _ = _
  rw [Nat.min_eq_left avail,ps]; rfl

end ProvableZdr.Llama2c.Musl.Stdio.ReadFileScalar
