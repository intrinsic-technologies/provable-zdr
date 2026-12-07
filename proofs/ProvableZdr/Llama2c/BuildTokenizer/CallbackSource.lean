import ProvableZdr.Llama2c.BuildTokenizer.VectorReply
import ProvableZdr.Llama2c.Musl.Stdio.ReadFileEntry

namespace ProvableZdr.Llama2c.BuildTokenizer.NullCallback
open X86 X86Proofs X86Proofs.CFG X86Proofs.VM LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files
open LinuxUserProofs LinuxUserProofs.VM Img Musl.Stdio Musl.Stdio.ReadFileVector Musl.Stdio.ReadRequest

/-- Descriptor, inode, FILE buffer and kernel policy at the read callback.
    The caller destination is zero. The FILE buffer carries the current-space code-separation guard in `right.writable`. -/
structure Source (c : Call) (buf : Ptr) (fd : BitVec 32) (sp : AddressSpace) (size : Nat) (pages : Pages) (k : KernelData) where
  file : File c k
  descriptor : file.file.descriptor=fd.toNat
  contents : k.fileSystem.contents.get? file.file.file=some (.known size pages)
  right : Destination k sp buf 1024
  bufRange : AddressSpace.isUserRange buf.toNat 1024=true
  destRange : word c.args 2≠1 → AddressSpace.isUserRange (word c.args 6).toNat (directLength c)=true
  vectorRange : word c.args 2≠1 → (ReadRequest.vector c).toNat+32 ≤ AddressSpace.userAddressLimit
  small : requested c ≤ maxRwCount
  independent : ∀ r : ReadIovecRegularContext k (file.context buf sp).toTransfer, r.destinationFollowsSource=false
  scalar : (ReadFileScalar.regular (buf:=buf) (sp:=sp) file contents).destinationFollowsSource=false
  noKvm : NoKvm k
  protection : VectorNull.ZeroProtection k sp
  hole : sp.mappingAt? 0=none
  null : word c.args 6=0
  nonempty : word c.args 2≠1 → 0<directLength c
  nullPages : word c.args 2≠1 → NoFilePages sp 0 (directLength c)

structure Environment (c : Call) (buf : Ptr) (fd : BitVec 32) (sp : AddressSpace) (size : Nat) (pages : Pages) (k : KernelData)
    extends Source c buf fd sp size pages k where
  vector : word c.args 2≠1 → VectorRoom c buf k sp

private theorem minAddrAfter {a b} (timers : TimersExpired a b) : b.mmapMinAddr = a.mmapMinAddr := by
  induction timers with
  | refl => rfl
  | expire _ _ _ _ _ ih => exact ih

set_option maxRecDepth 8192 in
theorem Source.pendingAfter {c buf fd sp size pages tid k before} (src : Source c buf fd sp size pages c.mem)
    (pre : Input c buf fd) (times : TimersExpired (prepared c buf) before) (ph : PhaseChanged before k tid) (cur : k.current=some tid) :
    ∃ e : Environment c buf fd sp size pages k,
      e.file.file.openFile=src.file.file.openFile ∧ e.file.file.file=src.file.file.file ∧
      e.file.file.entry=src.file.file.entry := by
  have cur' := ph.current.symm.trans cur
  have phaseMem := ph.memory cur'
  have inc := And.intro (phaseMem.1.trans times.memory.1) (phaseMem.2.trans times.memory.2.1)
  obtain ⟨b,back⟩ := (frame c buf).eq
  have selected : k.currentSpace?=c.mem.currentSpace? := inc.1.trans (by rw [back]; rfl)
  have view : Memory.space k=Memory.space c.mem := congrArg (·.getD {}) selected
  have table := ((Close.phase_table ph cur').trans (expiredSelection times).1).trans (by rw [back]; rfl : (prepared c buf).currentFileTable?=c.mem.currentFileTable?)
  have system := ((congrArg KernelData.fileSystem ph.eq_tasks).trans (expiredFileFrame times).1).trans
    (by change (prepared c buf).fileSystem=c.mem.fileSystem; rw [back])
  let f := src.file
  have atStart : (prepared c buf).openFiles.openFiles.get? f.file.entry.openFileId = some f.file.openFile := by
    rw [back]; exact f.file.openFilePresent
  have opened := expiredRegular times atStart f.file.targetIsFile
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
    have kept : Musl.IovecsAt k (ReadRequest.vector c) (ReadRequest.entries c buf) := by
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
    have initial := src.independent base
    unfold ReadIovecRegularContext.destinationFollowsSource at initial ⊢
    rw [sizeEq]; exact initial
  refine ⟨⟨⟨copied,src.descriptor,known,move src.right,src.bufRange,src.destRange,src.vectorRange,src.small,
    indep,src.scalar,ph.noKvm ?_,?_,src.hole,src.null,src.nonempty,src.nullPages⟩,vector⟩,rfl,rfl,rfl⟩
  · apply expiredNoKvm times
    rw [back]; exact ⟨src.noKvm.files,src.noKvm.vms⟩
  · have same : k.mmapMinAddr=c.mem.mmapMinAddr := ((congrArg KernelData.mmapMinAddr ph.eq_tasks).trans (minAddrAfter times)).trans
        (by change (prepared c buf).mmapMinAddr=_; rw [back]; rfl)
    exact src.protection.kept same

theorem Source.pending {c buf fd sp size pages tid k} (src : Source c buf fd sp size pages c.mem)
    (pre : Input c buf fd) (ph : PhaseChanged (prepared c buf) k tid) (cur : k.current=some tid) :
    ∃ e : Environment c buf fd sp size pages k,
      e.file.file.openFile=src.file.file.openFile ∧ e.file.file.file=src.file.file.file ∧
      e.file.file.entry=src.file.file.entry :=
  src.pendingAfter pre (.refl _) ph cur

end ProvableZdr.Llama2c.BuildTokenizer.NullCallback
