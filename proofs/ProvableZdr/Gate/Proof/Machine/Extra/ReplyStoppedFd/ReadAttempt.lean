import ProvableZdr.Gate.Proof.Machine.Extra.ReplyStoppedFd.ReadReady
import ProvableZdr.Gate.Proof.Machine.Extra.ReplyStoppedFd.ReadPipeReturn
import ProvableZdr.Gate.Proof.Machine.Extra.ReplyStoppedFd.ReadReturn
import ProvableZdr.Gate.Proof.Machine.Extra.ReplyStoppedFd.RetryHandler

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs Syscalls Syscalls.Files
open ProvableZdr.Gate.Contracts.Wire (ok_bind)

private theorem checkedReturns {c : Context} {tab sp t tid entry last value}
    (d : DescriptorContext c.kernel tab) (b n : BitVec 64) (target : ScalarReadTarget d)
    (cur : c.kernel.current = some tid) (row : c.kernel.currentTask? = some t)
    (space : c.kernel.currentSpace? = some sp) (parent : t.space = ⟨0⟩) (phase : t.phase = .syscall entry)
    (regions : ParentRegions c.kernel) (pages : WriterPages c.kernel)
    (alloc : VM.WritablePrefixAllocated c.kernel b.toNat n.toNat)
    (safe : VM.NoKvm c.kernel) (empty : c.events = []) (active : c.failedGrowths ≠ none)
    (ran : (checkedRead d sp b n).run c = .ok (.returns value,last)) :
    last.kernel.currentTask? = some t ∧ VM.NoKvm last.kernel := by
  unfold checkedRead at ran
  rw [StateT.run_bind] at ran
  have supported (support : ∃ props, d.openFile.target.properties = some props ∧ props.readSupport = .present)
      (method : ∀ access, (FileOperations.read d sp b n access).run c = .ok (.returns value,last) →
        last.kernel.currentTask? = some t ∧ VM.NoKvm last.kernel) :
      last.kernel.currentTask? = some t ∧ VM.NoKvm last.kernel := by
    obtain ⟨check,got⟩ := (privconst% ProvableZdr.Gate.Proof.Machine.Extra.ReplyStoppedFd.ReadTargets
      ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases.supportedRead) d support b n c
    rw [got,ok_bind] at ran
    cases check with
    | error err => cases ran; exact ⟨row,safe⟩
    | ok access => exact method access ran
  cases target with
  | unreadable no =>
    simp only [checkRead,no,StateT.run_pure] at ran
    cases ran
    exact ⟨row,safe⟩
  | nsm node kind =>
    obtain ⟨err,got⟩ := nsmReadCheck d kind b.toNat n.toNat
    rw [got,ok_bind] at ran
    cases ran
    exact ⟨row,safe⟩
  | pipe id p kind live =>
    apply supported (by rw [kind]; exact ⟨_,rfl,rfl⟩)
    intro access act
    unfold FileOperations.read at act
    split at act <;> rename_i tgt <;> rw [kind] at tgt <;> try (cases tgt; done)
    cases tgt
    exact pipeReadReturns pages active live cur row space parent phase safe act
  | socket id sock st kind live proto =>
    apply supported (by rw [kind]; exact ⟨_,rfl,rfl⟩)
    intro access act
    unfold FileOperations.read at act
    split at act <;> rename_i tgt <;> rw [kind] at tgt <;> try (cases tgt; done)
    cases tgt
    split at act
    · cases act; exact ⟨row,safe⟩
    · apply socketReadReturns (it := Socket.Stream.scalar d.entry.openFileId (Socket.Message.effectiveFlags d.openFile 0) b
        (min n.toNat maxRwCount)) d.openFilePresent kind live proto _ pages active cur row space parent phase safe act
      change Socket.Message.effectiveFlags d.openFile 0 &&& ~~~Socket.Message.MSG_DONTWAIT = 0
      unfold Socket.Message.effectiveFlags
      split <;> decide
  | file id md size ps kind present reg ordinary tmpfs contents =>
    apply supported (by rw [kind]; exact ⟨_,rfl,rfl⟩)
    intro access act
    unfold FileOperations.read at act
    split at act <;> rename_i tgt <;> rw [kind] at tgt <;> try (cases tgt; done)
    cases tgt
    let f : FileContext c.kernel tab := {d with file := id, metadata := md, targetIsFile := kind, metadataPresent := present}
    have checked := scalarFileRead f b n reg contents ordinary tmpfs row parent space regions alloc safe empty active
    change (Read.executeFile f.toDescriptorContext sp b n).run c = _ at act
    rw [act] at checked
    exact ⟨checked.2.trans row,checked.1⟩

/-- A read whose descriptor names a socket. -/
def SocketRead (k : KernelData) (tab : FileTable) (a : Read.Arguments) : Prop :=
  ∃ entry f id, tab.descriptors.get? a.descriptor.toNat = some entry ∧
    k.openFiles.openFiles.get? entry.openFileId = some f ∧ f.target = .socket id

theorem scalarReadAttempt {c : Context} {tab sp t tid entry} (a : Read.Arguments)
    (cur : c.kernel.current = some tid) (row : c.kernel.currentTask? = some t)
    (table : c.kernel.currentFileTable? = some tab) (space : c.kernel.currentSpace? = some sp)
    (parent : t.space = ⟨0⟩) (phase : t.phase = .syscall entry)
    (targets : ∀ d : DescriptorContext c.kernel tab, ScalarReadTarget d) (regions : ParentRegions c.kernel)
    (pages : WriterPages c.kernel) (alloc : VM.WritablePrefixAllocated c.kernel a.buffer.toNat a.count.toNat)
    (safe : VM.NoKvm c.kernel) (empty : c.events = []) (active : c.failedGrowths ≠ none)
    (span : SocketRead c.kernel tab a → SocketReadSpan c.kernel sp a.buffer.toNat a.count.toNat) :
    AttemptResult c ((Read.execute a).run c) ∧
      ∀ why, (Read.execute a).run c = .error why → SocketRead c.kernel tab a →
        ∀ sid start count left, why ≠ .input (.grewStack sid start count left) := by
  rcases readLookup a table space with absent | ⟨d,named,hit⟩
  · rw [absent]; exact ⟨⟨t,row,safe⟩,fun _ bad => by cases bad⟩
  rw [hit]
  have atFd : tab.descriptors.get? a.descriptor.toNat = some d.entry := by
    rw [← named]; exact d.descriptorPresent
  have sock : ∀ id, d.openFile.target = .socket id → SocketRead c.kernel tab a :=
    fun id kind => ⟨d.entry,d.openFile,id,atFd,d.openFilePresent,kind⟩
  cases ran : (checkedRead d sp a.buffer a.count).run c with
  | error why =>
    have stop := checkedReadStop d _ _ (targets d) cur row space parent phase regions pages alloc safe empty active
      (fun id kind => span (sock id kind)) ran
    refine ⟨stop.1,fun w same isSock => ?_⟩
    cases same
    obtain ⟨e,f,id,hitFd,hitFile,kind⟩ := isSock
    rw [atFd] at hitFd
    cases hitFd
    rw [d.openFilePresent] at hitFile
    cases hitFile
    exact stop.2 id kind
  | ok pair =>
    obtain ⟨out,last⟩ := pair
    refine ⟨?_,fun _ bad => by cases bad⟩
    cases out <;> try trivial
    exact ⟨t,checkedReturns d _ _ (targets d) cur row space parent phase regions pages alloc safe empty active ran⟩

end ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases
