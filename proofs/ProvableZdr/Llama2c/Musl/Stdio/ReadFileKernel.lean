import ProvableZdr.Llama2c.Musl.Stdio.ReadFileVector

namespace ProvableZdr.Llama2c.Musl.Stdio.ReadFileVector
open X86 X86Proofs LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files LinuxUserProofs LinuxUserProofs.VM Img ReadRequest

private theorem okBind {α β} (x : α) (f : α → Except Stop β) : (Except.ok x >>= f) = f x := rfl
private theorem errBind {α β} (e : Stop) (f : α → Except Stop β) : (Except.error e >>= f) = .error e := rfl

abbrev transfer {c k buf sp} (f : File c k) (r : ReadIovecRegularContext k (f.context buf sp).toTransfer) : SysM (BitVec 64) := do
  let choice ← Readv.Choice.read k (f.context buf sp) (some r)
  Readv.effect k (f.context buf sp) choice

/-- Dispatch a selected regular file through both input vector Img.entries and
the offset checks. The
unconsumed replies feed the transfer in their original order. -/
theorem dispatch {c buf k sp growths cpu} (f : File c k) (h : VectorRoom c buf k sp) (a : RawArguments)
    (iov : a.arg2 = vector c) (two : a.arg3.setWidth 32 = 2)
    (r : ReadIovecRegularContext k (f.context buf sp).toTransfer)
    (known : readIovecRegularContext? k (f.context buf sp).toTransfer = some r)
    (separate : r.destinationFollowsSource = false)
    (direct : Writable code k (word c.args 6) (directLength c)) (buffer : Writable code k buf 1024)
    (answers : List Answer) :
    (Readv.executeFile f.file.toDescriptorContext sp a.arg2 (a.arg3.setWidth 32)).run ⟨k,answers,[],growths,cpu⟩ =
      match VectorImport.scan 2 answers with
      | .error err => .error (.input err)
      | .ok (false,rest) => .ok (Errno.EFAULT.result,⟨k,rest,[],growths,cpu⟩)
      | .ok (true,rest) => (transfer f r).run ⟨k,rest,[],growths,cpu⟩ := by
  rw [iov,two]
  have imported := importVectors (growths:=growths) (cpu:=cpu) h answers
  have found := fileContext_selected f.file
  have modeled : gapOnDeviceNodeOrDevtmpfsFile "readv" f.file.metadata = pure () := by
    simp only [gapOnDeviceNodeOrDevtmpfsFile,reachesDevtmpfsFile,f.regular,f.tmpfs]; rfl
  have readable : f.file.openFile.readable? = some ⟨f.readable⟩ := by simp [OpenFile.readable?,f.readable]
  have valid : transferRange? f.file.openFile.offset (requested c) = some ⟨f.valid⟩ := by simp [transferRange?,f.valid]
  have buffered : gapOnDirectTransfer "readv" f.file = pure () := by
    have shmem : (FileSystemType.tmpfs.properties.implementation).any (·.buffersDirectIo) = true := rfl
    simp only [gapOnDirectTransfer,implementationOf,f.tmpfs,Option.bind_some,shmem,Bool.not_true,
      Bool.and_false,Bool.false_eq_true,↓reduceIte]
  simp only [Readv.executeFile,StateT.run_bind]
  change (StateT.run (importUserIovecs (vector c) 2) _ >>= _) = _
  rw [imported]
  cases scan : VectorImport.scan 2 answers with
  | error err => rfl
  | ok pair =>
    obtain ⟨ok,rest⟩ := pair
    cases ok
    · rfl
    · simp only [okBind,pure_bind,found,modeled,readable,valid,f.regular]
      have check := checkIovecsAccess_run_of_ok (growths:=growths) (cpu:=cpu) k .write (entries c buf)
        (transferBound (requested c) (r.size-f.file.openFile.offset) (requested c)) rest (access h direct buffer _)
      have raw := known
      unfold File.context at raw
      simp only [show (LinuxUser.FileKind.regular == .directory) = false by rfl,
        Bool.false_eq_true,↓reduceIte,raw,Option.any]
      erw [separate]
      simp only [Bool.false_eq_true,↓reduceIte,ReadIovecRegularContext.checkDestination,StateT.run_bind,
        buffered,StateT.run_pure]
      change (StateT.run (checkIovecsAccess .write (entries c buf) _) _ >>= _) = _
      erw [check]; rfl

private theorem vectorAllocated {c buf k sp} (h : VectorRoom c buf k sp)
    (direct : Writable code k (word c.args 6) (directLength c)) (buffer : Writable code k buf 1024) :
    IovecsWritableAllocated k (entries c buf) := by
  have part {p : Ptr} {len : Nat} (wr : Writable code k p len) : WritablePrefixAllocated k p.toNat len := by
    intro space selected m le _
    have sub := wr.sub (b := p) (k := m) (Nat.le_refl _) (Nat.add_le_add_left le p.toNat)
    have full := accessiblePrefix_of_accessible k p m .Memory_Write (.inr rfl) sub.2.1 sub.1 h.allocated
    have same : Memory.space k = space := congrArg (fun s : Option AddressSpace => s.getD {}) selected
    change (Memory.space k).accessiblePrefix k.backing .write p.toNat m = m at full
    exact same ▸ full
  intro vec member
  simp only [ReadRequest.entries, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · exact part direct
  · exact part buffer

/-- The raw syscall either refuses its input, encounters an iovec import
fault with the original kernel intact, or returns exactly a modeled regular
transfer outcome. The latter distinguishes EOF, short or full success and
the count retained after a copy fault. -/
private theorem fileOutcome {c buf k sp growths cpu} (f : File c k) (h : VectorRoom c buf k sp) (a : RawArguments)
    (iov : a.arg2 = vector c) (two : a.arg3.setWidth 32 = 2)
    (r : ReadIovecRegularContext k (f.context buf sp).toTransfer)
    (known : readIovecRegularContext? k (f.context buf sp).toTransfer = some r) (separate : r.destinationFollowsSource = false)
    (direct : Writable code k (word c.args 6) (directLength c)) (buffer : Writable code k buf 1024)
    (nofile : ∀ v ∈ entries c buf, NoFilePages sp v.address v.length) (answers : List Answer) :
    let ran := (Readv.executeFile f.file.toDescriptorContext sp a.arg2 (a.arg3.setWidth 32)).run ⟨k,answers,[],growths,cpu⟩
    (∃ err, (err = .missing ∨ err = .invalid) ∧ ran = .error (.input err)) ∨ ∃ v out rest,
      ((v = Errno.EFAULT.result ∧ out = k) ∨ ReadvTransferOutcome k (f.context buf sp) v out) ∧
      ran = .ok (v,⟨out,rest,[],growths,cpu⟩) := by
  dsimp only
  rw [dispatch f h a iov two r known separate direct buffer]
  cases scan : VectorImport.scan 2 answers with
  | error err => exact .inl ⟨err,VectorImport.scan_refused scan,rfl⟩
  | ok pair =>
    obtain ⟨ok,rest⟩ := pair
    cases ok
    · exact .inr ⟨_,_,_,.inl ⟨rfl,rfl⟩,rfl⟩
    · rcases readv_choice_answers (growths:=growths) (cpu:=cpu) k (f.context buf sp) r rest with failure|accepted
      · obtain ⟨err,kind,refused⟩ := failure
        exact .inl ⟨err,kind,by simp only [transfer,StateT.run_bind,refused,errBind]⟩
      · obtain ⟨choice,more,chosen⟩ := accepted
        have selected := h.selected
        obtain ⟨task, taskAt, spaceAt⟩ : ∃ task, k.currentTask? = some task ∧ k.space? task.space = some sp := by
          cases ht : k.currentTask? with
          | none => simp [KernelData.currentSpace?, ht] at selected
          | some task => exact ⟨task, rfl, by simpa [KernelData.currentSpace?, ht] using selected⟩
        obtain ⟨v, out, effect, ran⟩ := readv_effect_every (growths:=growths) (cpu:=cpu) k (f.context buf sp)
          choice more taskAt spaceAt nofile (vectorAllocated h direct buffer)
        exact .inr ⟨v,out,more,.inr effect,by simpa only [transfer,StateT.run_bind,chosen,okBind] using ran⟩

/-- Lift the scalar regular-file result to the syscall dispatcher outcome. -/
theorem execute {c buf k sp growths cpu} (f : File c k) (h : VectorRoom c buf k sp) (a : RawArguments)
    (fd : (a.arg1.setWidth 32).toNat = f.file.descriptor) (iov : a.arg2 = vector c) (two : a.arg3.setWidth 32 = 2)
    (r : ReadIovecRegularContext k (f.context buf sp).toTransfer)
    (known : readIovecRegularContext? k (f.context buf sp).toTransfer = some r) (separate : r.destinationFollowsSource = false)
    (direct : Writable code k (word c.args 6) (directLength c)) (buffer : Writable code k buf 1024)
    (nofile : ∀ v ∈ entries c buf, NoFilePages sp v.address v.length) (answers : List Answer) :
    let ran := (Readv.execute (Readv.Arguments.decode a)).run ⟨k,answers,[],growths,cpu⟩
    (∃ err, (err = .missing ∨ err = .invalid) ∧ ran = .error (.input err)) ∨ ∃ v out rest,
      ((v = Errno.EFAULT.result ∧ out = k) ∨ ReadvTransferOutcome k (f.context buf sp) v out) ∧
      ran = .ok (.returns v,⟨out,rest,[],growths,cpu⟩) := by
  dsimp only
  rw [vfs f a h.selected fd, StateT.run_map]
  rcases fileOutcome f h a iov two r known separate direct buffer nofile answers with refused | accepted
  · obtain ⟨err, kind, failed⟩ := refused
    exact .inl ⟨err, kind, by rw [failed]; rfl⟩
  · obtain ⟨v, out, rest, effect, done_⟩ := accepted
    exact .inr ⟨v, out, rest, effect, by rw [done_]; rfl⟩

end ProvableZdr.Llama2c.Musl.Stdio.ReadFileVector
