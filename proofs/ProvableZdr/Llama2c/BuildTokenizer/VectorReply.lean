import ProvableZdr.Llama2c.BuildTokenizer.ZeroMapping
import ProvableZdr.Llama2c.Musl.Stdio.ReadFileScalar

namespace ProvableZdr.Llama2c.BuildTokenizer.VectorNull
open X86 X86Proofs LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files LinuxUserProofs LinuxUserProofs.VM
open Musl.Stdio Musl.Stdio.ReadRequest Musl.Stdio.ReadFileVector

private theorem bindOk {α β} (x : α) (f : α → Except Stop β) : (Except.ok x >>= f)=f x := rfl

/-- The scalar regular-file readv handler on both stack iovecs. -/
private theorem dispatchFile {c buf k sp growths cpu} (f : File c k) (h : VectorRoom c buf k sp)
    (r : ReadIovecRegularContext k (f.context buf sp).toTransfer)
    (known : readIovecRegularContext? k (f.context buf sp).toTransfer=some r) (indep : r.destinationFollowsSource=false)
    (null : word c.args 6=0) (hole : sp.mappingAt? 0=none) (policy : ZeroProtection k sp)
    (buffer : Destination k sp buf 1024) (answers : List Answer) :
    (Readv.executeFile f.file.toDescriptorContext sp (vector c) 2).run ⟨k,answers,[],growths,cpu⟩ =
      match VectorImport.scan 2 answers with
      | .error err => .error (.input err)
      | .ok (false,rest) => .ok (Errno.EFAULT.result,⟨k,rest,[],growths,cpu⟩)
      | .ok (true,rest) => (transfer f r).run ⟨k,rest,[],growths,cpu⟩ := by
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
    · simp only [bindOk,pure_bind,found,modeled,readable,valid,f.regular]
      have room (n : Nat) : IovecsAccessOk k .write (entries c buf) n := by
        refine ⟨?_,ReadFileScalar.access buffer (Nat.min_le_right ..),trivial⟩
        change AccessOk k .write (word c.args 6).toNat _
        rw [null]
        exact policy.access _ h.selected hole
      have raw := known
      unfold File.context at raw
      simp only [show (LinuxUser.FileKind.regular == .directory) = false by rfl,Bool.false_eq_true,↓reduceIte,raw,Option.any]
      erw [indep]
      simp only [Bool.false_eq_true,↓reduceIte,ReadIovecRegularContext.checkDestination,StateT.run_bind,
        buffered,StateT.run_pure]
      change (StateT.run (checkIovecsAccess .write (entries c buf) _) _ >>= _) = _
      erw [checkIovecsAccess_run_of_ok (growths:=growths) (cpu:=cpu) k .write (entries c buf) _ rest (room _)]
      rfl

/-- Import both stack iovecs in order, including an import failure, then
    dispatch with the non-growing hole at zero and the actual FILE buffer. -/
theorem dispatch {c buf k sp growths cpu} (f : File c k) (h : VectorRoom c buf k sp)
    (a : RawArguments) (fd : (a.arg1.setWidth 32).toNat=f.file.descriptor) (iov : a.arg2=vector c)
    (two : a.arg3.setWidth 32=2) (r : ReadIovecRegularContext k (f.context buf sp).toTransfer)
    (known : readIovecRegularContext? k (f.context buf sp).toTransfer=some r) (indep : r.destinationFollowsSource=false)
    (null : word c.args 6=0) (hole : sp.mappingAt? 0=none) (policy : ZeroProtection k sp)
    (buffer : Destination k sp buf 1024) (answers : List Answer) :
    (Readv.execute (Readv.Arguments.decode a)).run ⟨k,answers,[],growths,cpu⟩ =
      match VectorImport.scan 2 answers with
      | .error err => .error (.input err)
      | .ok (false,rest) => .ok (.returns Errno.EFAULT.result,⟨k,rest,[],growths,cpu⟩)
      | .ok (true,rest) => (Outcome.returns <$> transfer f r).run ⟨k,rest,[],growths,cpu⟩ := by
  rw [vfs f a h.selected fd,iov,two,StateT.run_map,
    dispatchFile (growths:=growths) (cpu:=cpu) f h r known indep null hole policy buffer answers]
  cases VectorImport.scan 2 answers with
  | error => rfl
  | ok pair =>
    obtain ⟨ok,rest⟩ := pair
    cases ok
    · rfl
    · simp only [StateT.run_map]

/-- Rejected answer packets, errors with the original kernel, and EOF with
    the original offset exhaust the dispatcher. In particular no transfer
    writes even the second iovec's writable FILE buffer. -/
theorem every {c buf k sp} (f : File c k) (h : VectorRoom c buf k sp)
    (a : RawArguments) (fd : (a.arg1.setWidth 32).toNat=f.file.descriptor) (iov : a.arg2=vector c)
    (two : a.arg3.setWidth 32=2) (r : ReadIovecRegularContext k (f.context buf sp).toTransfer)
    (known : readIovecRegularContext? k (f.context buf sp).toTransfer=some r) (indep : r.destinationFollowsSource=false)
    (null : word c.args 6=0) (len : 0<directLength c) (hole : sp.mappingAt? 0=none)
    (policy : ZeroProtection k sp) (buffer : Destination k sp buf 1024) (noKvm : NoKvm k)
    (nofile : ∀ v ∈ entries c buf, NoFilePages sp v.address v.length)
    (allocated : IovecsWritableAllocated k (entries c buf))
    (answers : List Answer) (cpu : CpuInfo) :
    (∃ err, Syscalls.execute k 19 a answers cpu=.error (.input err)) ∨
    ∃ raw out, Result f raw out ∧ Syscalls.execute k 19 a answers cpu=.ok ⟨.returns raw,out,[]⟩ := by
  let body := Readv.execute (Readv.Arguments.decode a)
  let start : Context := ⟨k,answers,[],some [],cpu⟩
  have evaluated := dispatch (growths:=some []) (cpu:=cpu) f h a fd iov two r known indep null hole policy buffer answers
  have refuse (err) (which : err=.missing ∨ err=.invalid) (bad : body.run start=.error (.input err)) :
      ∃ e, Syscalls.execute k 19 a answers cpu=.error (.input e) := by
    have refused := growingStacks_run_refused body ⟨k,answers,[],none,cpu⟩ err
      (by rcases which with rfl|rfl <;> exact fun _ _ _ _ => nofun) bad
    exact ⟨err,runOutcome_release_error k answers (growingStacks body) _ refused⟩
  have done_ (v out rest) (effect : Result f v out) (run : body.run start=.ok (.returns v,⟨out,rest,[],some [],cpu⟩)) :
      (∃ e, Syscalls.execute k 19 a answers cpu=.error (.input e)) ∨
      ∃ raw next, Result f raw next ∧ Syscalls.execute k 19 a answers cpu=.ok ⟨.returns raw,next,[]⟩ := by
    have present : k.currentTask?.isSome=true := by
      cases q : k.currentTask? with
      | none => have sel:=h.selected; simp [KernelData.currentSpace?,q] at sel
      | some => rfl
    have ready : NoKvm out ∧ out.currentTask?.isSome=true := by
      cases effect with
      | error => exact ⟨noKvm,present⟩
      | eof => exact ⟨noKvm_setOpenFileOffset noKvm _ _ _ (by intro o; rw [f.file.targetIsFile]; exact nofun),present⟩
    have grown := growingStacks_run_ok body ⟨k,answers,[],none,cpu⟩ _ _ run
    exact runOutcome_release_every (body:=growingStacks body) (Result f) effect
      (rest:=rest) (growths:=none) (cpu':=cpu) grown ready.1.allKvmReferenced ready.2
  cases q : VectorImport.scan 2 answers with
  | error e => rw [q] at evaluated; exact .inl (refuse _ (VectorImport.scan_refused q) evaluated)
  | ok pair =>
    obtain ⟨ok,rest⟩ := pair
    rw [q] at evaluated
    cases ok
    · exact done_ _ _ _ (.error .copyFault) evaluated
    · rcases readv_choice_answers (growths:=some []) (cpu:=cpu) k (f.context buf sp) r rest with fail|ok
      · obtain ⟨err,which,refused⟩ := fail
        have e : (transfer f r).run ⟨k,rest,[],some [],cpu⟩=.error (.input err) := by
          simp only [transfer,StateT.run_bind,refused]; rfl
        exact Or.inl (refuse err which (evaluated.trans (by simp only [StateT.run_map,e]; rfl)))
      · obtain ⟨choice,remaining,chosen⟩ := ok
        obtain ⟨task,taskAt,spaceAt⟩ : ∃ task, k.currentTask? = some task ∧ k.space? task.space = some sp := by
          have selected := h.selected
          cases ht : k.currentTask? with
          | none => simp [KernelData.currentSpace?,ht] at selected
          | some task => exact ⟨task,rfl,by simpa [KernelData.currentSpace?,ht] using selected⟩
        obtain ⟨v,out,eff,ran⟩ := readv_effect_every (growths:=some []) (cpu:=cpu) k (f.context buf sp) choice remaining
          taskAt spaceAt nofile allocated
        have e : (transfer f r).run ⟨k,rest,[],some [],cpu⟩=.ok (v,⟨out,remaining,[],some [],cpu⟩) := by
          simpa only [transfer,StateT.run_bind,chosen,bindOk] using ran
        exact done_ v out remaining (result f hole null len (.inr eff)) (evaluated.trans (by simp only [StateT.run_map,e]; rfl))

/-- A first iovec inside the unmapped zero page shows no file page. -/
theorem nullPages {sp : AddressSpace} {n : Nat} (hole : sp.mappingAt? 0 = none) (small : n ≤ BackingStore.pageSize) :
    NoFilePages sp 0 n := by
  intro page lo hi m found
  have pos : 0 < BackingStore.pageSize := by decide
  have top : (0 + n - 1) / BackingStore.pageSize = 0 := Nat.div_eq_of_lt (by omega)
  obtain rfl : page = 0 := by omega
  have e : sp.mapping? 0 = none := by simpa [AddressSpace.mappingAt?] using hole
  rw [e] at found; cases found

/-- A null first iovec has an empty writable prefix, so its allocation
obligation is vacuous. -/
theorem nullAllocated {k : KernelData} {sp : AddressSpace} {n : Nat} (sel : k.currentSpace? = some sp)
    (hole : sp.mappingAt? 0 = none) (pos : 0 < n) : WritablePrefixAllocated k 0 n := by
  intro space selected m le within
  obtain rfl : space = sp := Option.some.inj (selected.symm.trans sel)
  have byte : space.readByte? k.backing .write 0 = none := by
    simp [AddressSpace.readByte?,AddressSpace.resolve,hole]
  have failed : (space.readPrefix k.backing .write 0 n).bytes = [] := by
    cases n with
    | zero => omega
    | succ n => simp [AddressSpace.readPrefix,byte]
  rw [failed] at within
  obtain rfl : m = 0 := by simpa using within
  simp [AddressSpace.accessiblePrefix]

end ProvableZdr.Llama2c.BuildTokenizer.VectorNull
