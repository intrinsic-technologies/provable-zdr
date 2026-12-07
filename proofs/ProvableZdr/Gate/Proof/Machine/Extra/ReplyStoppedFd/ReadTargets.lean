import ProvableZdr.Gate.Proof.Machine.Extra.ReplyStoppedFd.ReadPipe
import ProvableZdr.Gate.Proof.Machine.Extra.ReplyStoppedFd.ReadSocket
import ProvableZdr.Gate.Proof.Machine.Extra.ReplyStoppedFd.ReadRegular

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs Syscalls Syscalls.Files
open ProvableZdr.Gate.Contracts.Wire (ok_bind)

/-- A scalar read of an NSM descriptor returns EBADF or EINVAL during
the VFS checks, before dispatching to a driver method. -/
theorem nsmReadCheck {c : Context} {table node} (d : DescriptorContext c.kernel table)
    (target : d.openFile.target = .driver (.nsm node)) (b n : Nat) :
    ∃ value, (checkRead "read" d b n).run c = .ok (.error value,c) := by
  cases read : d.openFile.readable? <;>
    simp [checkRead,read,transferSupport,target,OpenTarget.properties,DriverFile.readSupport,
      pure,StateT.pure,StateT.run,bind,StateT.bind,Except.bind,Except.pure]


/-- Descriptor evidence needed by a first scalar read, including descriptions
whose access mode makes the read return immediately. -/
inductive ScalarReadTarget {k : KernelData} {table : FileTable} (d : DescriptorContext k table) : Prop where
  | unreadable (no : d.openFile.readable? = none)
  | nsm (node) (kind : d.openFile.target = .driver (.nsm node))
  | pipe (id p) (kind : d.openFile.target = .pipe id) (live : k.pipe? id = some p)
  | socket (id sock st) (kind : d.openFile.target = .socket id)
      (live : k.socket? id = some sock) (vsock : sock.protocolState = .vsock st)
  | file (id md size pages) (target : d.openFile.target = .file id)
      (present : k.fileSystem.metadata.get? id = some md) (kind : md.kind = .regular)
      (ordinary : reachesDevtmpfsFile md = false)
      -- lean-x86: a regular read's `gapOnDirectTransfer` is quiet only on tmpfs.
      (tmpfs : md.fileSystemType = some .tmpfs)
      (contents : k.fileSystem.contents.get? id = some (.known size pages))

def checkedRead {k : KernelData} {table} (d : DescriptorContext k table) (sp : AddressSpace)
    (b n : BitVec 64) : SysM Outcome := do
  match ← checkRead "read" d b.toNat n.toNat with
  | .error value => return .returns value
  | .ok access => FileOperations.read d sp b n access

private theorem supportedRead {k : KernelData} {tab} (d : DescriptorContext k tab)
    (support : ∃ props, d.openFile.target.properties = some props ∧ props.readSupport = .present)
    (b n : BitVec 64) (c : Context) :
    ∃ result, (checkRead "read" d b.toNat n.toNat).run c = .ok (result,c) := by
  obtain ⟨props,found,yes⟩ := support
  cases readable : d.openFile.readable? <;> by_cases user : AddressSpace.isUserRange b.toNat n.toNat = true <;>
    simp [checkRead,readable,transferSupport,found,yes,user,pure,StateT.pure,StateT.run,bind,
      StateT.bind,Except.bind,Except.pure]

theorem checkedReadStop {c : Context} {table : FileTable} {tid t entry sp why}
    (d : DescriptorContext c.kernel table) (b n : BitVec 64) (target : ScalarReadTarget d)
    (cur : c.kernel.current = some tid) (row : c.kernel.currentTask? = some t)
    (space : c.kernel.currentSpace? = some sp) (parent : t.space = ⟨0⟩) (phase : t.phase = .syscall entry)
    (regions : ParentRegions c.kernel) (pages : WriterPages c.kernel)
    (alloc : VM.WritablePrefixAllocated c.kernel b.toNat n.toNat)
    (safe : VM.NoKvm c.kernel) (empty : c.events = []) (active : c.failedGrowths ≠ none)
    (span : ∀ id, d.openFile.target = .socket id → SocketReadSpan c.kernel sp b.toNat n.toNat)
    (failed : (checkedRead d sp b n).run c = .error why) :
    ReadStop c.kernel c why ∧
      ∀ id, d.openFile.target = .socket id → ∀ sid start count left, why ≠ .input (.grewStack sid start count left) := by
  unfold checkedRead at failed
  rw [StateT.run_bind] at failed
  cases target with
  | unreadable no =>
    simp only [checkRead,no,StateT.run_pure] at failed
    cases failed
  | nsm node kind =>
    obtain ⟨value,checked⟩ := nsmReadCheck d kind b.toNat n.toNat
    rw [checked,ok_bind] at failed
    cases failed
  | pipe id pipe kind =>
    rename_i live
    obtain ⟨access,checked⟩ := supportedRead d (by rw [kind]; exact ⟨_,rfl,rfl⟩) b n c
    rw [checked,ok_bind] at failed
    cases access with
    | error value => cases failed
    | ok readable =>
      dsimp only at failed
      unfold FileOperations.read at failed
      split at failed <;> rename_i tgt <;> rw [kind] at tgt <;> try (cases tgt; done)
      cases tgt
      exact ⟨scalarPipeReadStop pages active live cur row space parent phase failed,
        fun _ other => by rw [kind] at other; cases other⟩
  | socket id sock st kind live vsock =>
    obtain ⟨access,checked⟩ := supportedRead d (by rw [kind]; exact ⟨_,rfl,rfl⟩) b n c
    rw [checked,ok_bind] at failed
    cases access with
    | error value => cases failed
    | ok readable =>
      dsimp only at failed
      unfold FileOperations.read at failed
      split at failed <;> rename_i tgt <;> rw [kind] at tgt <;> try (cases tgt; done)
      cases tgt
      split at failed
      · cases failed
      · obtain ⟨fits,access⟩ := span id kind
        have flags : Socket.Message.effectiveFlags d.openFile 0 &&& ~~~Socket.Message.MSG_DONTWAIT = 0 := by
          unfold Socket.Message.effectiveFlags
          split <;> decide
        have stop := scalarReceiveStop
          (it := Socket.Stream.scalar d.entry.openFileId (Socket.Message.effectiveFlags d.openFile 0) b
            (min n.toNat maxRwCount)) (a := b.toNat)
          d.openFilePresent kind live vsock flags pages active cur row space parent phase rfl
          (Nat.le_trans (Nat.add_le_add_left (Nat.min_le_left _ _) _) fits)
          (fun m le => access m (Nat.le_trans le (Nat.min_le_left _ _))) failed
        exact ⟨stop.1,fun _ _ => stop.2⟩
  | file id md size ps kind present reg ordinary tmpfs contents =>
    obtain ⟨access,checked⟩ := supportedRead d (by rw [kind]; exact ⟨_,rfl,rfl⟩) b n c
    rw [checked,ok_bind] at failed
    cases access with
    | error value => cases failed
    | ok readable =>
      dsimp only at failed
      unfold FileOperations.read at failed
      split at failed <;> rename_i tgt <;> rw [kind] at tgt <;> try (cases tgt; done)
      cases tgt
      let f : FileContext c.kernel table := {d with file := id, metadata := md, targetIsFile := kind, metadataPresent := present}
      have checked := scalarFileRead f b n reg contents ordinary tmpfs row parent space regions alloc safe empty active
      change (Read.executeFile f.toDescriptorContext sp b n).run c = _ at failed
      rw [failed] at checked
      exact ⟨checked,fun _ other => by rw [kind] at other; cases other⟩


/-- Descriptor lookup changes no state. On a held slot the scalar read enters
the checked VFS operation with the actual descriptor and original context. -/
theorem readLookup {c : Context} (a : Read.Arguments) {tab sp}
    (table : c.kernel.currentFileTable? = some tab) (space : c.kernel.currentSpace? = some sp) :
    (Read.execute a).run c = .ok (.returns Errno.EBADF.result,c) ∨
    ∃ d : DescriptorContext c.kernel tab, d.descriptor = a.descriptor.toNat ∧
      (Read.execute a).run c = (checkedRead d sp a.buffer a.count).run c := by
  have missing (lookup : (descriptorContext? c.kernel tab a.descriptor.toNat).run c = .ok (none,c)) :
      (Read.execute a).run c = .ok (.returns Errno.EBADF.result,c) := by
    simp only [Read.execute,getFileTable,getAddressSpace,StateT.run_bind,StateT.run_get,pure_bind,
      table,space,StateT.run_pure,lookup,ok_bind]
    rfl
  cases atFd : tab.descriptors.get? a.descriptor.toNat with
  | none => exact .inl (missing (VM.descriptorContext_run_none _ _ _ _ atFd))
  | some entry =>
    cases atFile : c.kernel.openFiles.openFiles.get? entry.openFileId with
    | none => exact .inl (missing (VM.descriptorContext_run_dangling _ _ _ _ _ atFd atFile))
    | some f =>
      let d : DescriptorContext c.kernel tab := ⟨a.descriptor.toNat,entry,f,atFd,atFile⟩
      have selected : (descriptorContext? c.kernel tab a.descriptor.toNat).run c = .ok (some d,c) :=
        VM.descriptorContext_run c.kernel tab a.descriptor.toNat entry f c atFd atFile
      right
      refine ⟨d,rfl,?_⟩
      simp only [Read.execute,getFileTable,getAddressSpace,StateT.run_bind,StateT.run_get,pure_bind,
        table,space,StateT.run_pure,selected,ok_bind,checkedRead]
      cases checked : (checkRead "read" d a.buffer.toNat a.count.toNat).run c with
      | error e => rfl
      | ok pair => obtain ⟨access,mid⟩ := pair; cases access <;> rfl

end ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases
