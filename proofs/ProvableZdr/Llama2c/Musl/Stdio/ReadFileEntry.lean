import ProvableZdr.Llama2c.Musl.Stdio.TimerFrame
import ProvableZdr.Llama2c.Musl.Stdio.ReadFileRoute
import ProvableZdr.Llama2c.Musl.Stdio.CloseEntry

namespace ProvableZdr.Llama2c.Musl.Stdio.ReadFile
open X86 X86Proofs X86Proofs.CFG X86Proofs.VM LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files
open LinuxUserProofs LinuxUserProofs.VM Img ReadFileVector ReadRequest

/-- All file and destination facts at public callback entry, before the
binary writes its vector table or the VM changes the current task's phase. -/
structure Source (c : Call) (buf : Ptr) (fd : BitVec 32) (sp : AddressSpace) (size : Nat) (pages : Pages) where
  file : File c c.mem
  descriptor : file.file.descriptor = fd.toNat
  contents : c.mem.fileSystem.contents.get? file.file.file = some (.known size pages)
  left : Destination c.mem sp (word c.args 6) (directLength c)
  right : Destination c.mem sp buf 1024
  separate : Apart c.mem (word c.args 6) (directLength c) buf 1024
  codeApart : ∀ v ∈ entries c buf, CodeApart c.mem code sp v.address v.length
  bufRange : AddressSpace.isUserRange buf.toNat 1024 = true
  destRange : word c.args 2 ≠ 1 → AddressSpace.isUserRange (word c.args 6).toNat (directLength c) = true
  vectorRange : word c.args 2 ≠ 1 → (ReadRequest.vector c).toNat+32 ≤ AddressSpace.userAddressLimit
  small : requested c ≤ maxRwCount
  vector : ∀ r : ReadIovecRegularContext c.mem (file.context buf sp).toTransfer, r.destinationFollowsSource = false
  scalar : (ReadFileScalar.regular (buf:=buf) (sp:=sp) file contents).destinationFollowsSource = false
  noKvm : NoKvm c.mem

set_option maxRecDepth 8192 in
theorem Source.pendingAfter {c buf fd sp size pages tid k k₀} (src : Source c buf fd sp size pages)
    (pre : Input c buf fd) (expired : TimersExpired (prepared c buf) k₀) (ph : PhaseChanged k₀ k tid) (cur : k.current=some tid) :
    ∃ e : Environment c buf fd sp size pages k,
      e.file.file.openFile=src.file.file.openFile ∧ e.file.file.file=src.file.file.file ∧
      e.file.file.entry=src.file.file.entry := by
  have cur' := ph.current.symm.trans cur
  have mem := ph.memory cur'
  have inc := And.intro (mem.1.trans expired.memory.1) (mem.2.trans expired.memory.2.1)
  obtain ⟨b,back⟩ := (frame c buf).eq
  have selected : k.currentSpace?=c.mem.currentSpace? := inc.1.trans (by rw [back]; rfl)
  have view : Memory.space k=Memory.space c.mem := congrArg (·.getD {}) selected
  have table := ((Close.phase_table ph cur').trans (expiredSelection expired).1).trans (by rw [back]; rfl : (prepared c buf).currentFileTable?=c.mem.currentFileTable?)
  have system := ((congrArg KernelData.fileSystem ph.eq_tasks).trans (expiredFileFrame expired).1).trans
    (by change (prepared c buf).fileSystem=c.mem.fileSystem; rw [back])
  let f := src.file
  have startFile : (prepared c buf).openFiles.openFiles.get? f.file.entry.openFileId = some f.file.openFile := by
    rw [back]
    exact f.file.openFilePresent
  have opened := expiredRegular expired startFile f.file.targetIsFile
  let desc : FileContext k f.table := { f.file with
    openFilePresent := (congrArg KernelData.openFiles ph.eq_tasks) ▸ opened
    metadataPresent := system ▸ f.file.metadataPresent }
  let copied : File c k := ⟨f.table,table.trans f.selected,desc,f.readable,f.regular,f.tmpfs,f.valid⟩
  have known : k.fileSystem.contents.get? copied.file.file = some (.known size pages) := system ▸ src.contents
  have page : k.backing.nextPage=c.mem.backing.nextPage :=
    (congrArg BackingStore.nextPage inc.2).trans (frame c buf).nextPage
  have move {p n} (w : Destination c.mem sp p n) : Destination k sp p n :=
    ⟨selected.trans w.selected,⟨w.writable.1,Accessible.of_space' view w.writable.2.1,fun x hx => Apart.of_space' view (w.writable.2.2 x hx)⟩,
      w.nofile,fun a pg off loc => page ▸ w.allocated a pg off loc,w.injective.of_space view⟩
  have vector (one : word c.args 2 ≠ 1) : VectorRoom c buf k sp := by
    have words := asIovecs pre
    have kept : Musl.IovecsAt k (ReadRequest.vector c) (entries c buf) := by
      refine ⟨⟨words.1.1,Accessible.of_space' (congrArg (·.getD {}) inc.1) words.1.2⟩,fun i hi => ?_⟩
      rw [Musl.memLoad_of_memory inc.1 inc.2,Musl.memLoad_of_memory inc.1 inc.2]; exact words.2 i hi
    refine ⟨selected.trans src.right.selected,kept,src.vectorRange one,?_,src.small,src.destRange one,src.bufRange⟩
    intro a pg off loc
    exact page ▸ src.right.allocated _ _ _ (by rwa [view,show Memory.space c.mem=sp from congrArg (·.getD {}) src.right.selected] at loc)
  have indep (r : ReadIovecRegularContext k (copied.context buf sp).toTransfer) : r.destinationFollowsSource=false := by
    obtain ⟨base,_,sz,_⟩ := resolve f buf sp src.contents
    have sizeEq : r.size = base.size := by
      have data := r.contentsPresent
      change k.fileSystem.contents.get? copied.file.file = some (.known _ _) at data
      exact (FileContents.known.inj (Option.some.inj (data.symm.trans known))).1.trans sz.symm
    have initial := src.vector base
    unfold ReadIovecRegularContext.destinationFollowsSource at initial ⊢
    rw [sizeEq]; exact initial
  refine ⟨⟨copied,src.descriptor,known,move src.left,move src.right,Apart.of_space' view src.separate,?_,
    src.bufRange,src.small,vector,indep,src.scalar,ph.noKvm ?_⟩,rfl,rfl,rfl⟩
  · intro v hv sid space found
    apply src.codeApart v hv sid space
    have spaces : k.spaces=c.mem.spaces := ((congrArg KernelData.spaces ph.eq_tasks).trans (expiredSelection expired).2).trans (by change (prepared c buf).spaces=_; rw [back])
    change k.spaces.get? sid=some space at found; rwa [spaces] at found
  · apply expiredNoKvm expired
    rw [back]; exact ⟨src.noKvm.files,src.noKvm.vms⟩

theorem Source.pending {c buf fd sp size pages tid k} (src : Source c buf fd sp size pages)
    (pre : Input c buf fd) (ph : PhaseChanged (prepared c buf) k tid) (cur : k.current=some tid) :
    ∃ e : Environment c buf fd sp size pages k,
      e.file.file.openFile=src.file.file.openFile ∧ e.file.file.file=src.file.file.file ∧
      e.file.file.entry=src.file.file.entry :=
  src.pendingAfter pre (.refl _) ph cur

end ProvableZdr.Llama2c.Musl.Stdio.ReadFile
