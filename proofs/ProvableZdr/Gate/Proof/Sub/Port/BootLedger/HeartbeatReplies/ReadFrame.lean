import ProvableZdr.Gate.Contracts.Wire.ReadDispatch
import ProvableZdr.Gate.Contracts.Wire.QueueTables
import ProvableZdr.Gate.Proof.Sub.Port.BootLedger.HeartbeatReplies.WriteKernel

/-! # Boot ledger: what a connected scalar socket read keeps

`SockFrame k u`: the descriptor tables, the open-file table, the selected task, the KVM state
and every socket's peer are kept. A scatter keeps the socket table, a queue step changes one
connected stream's queue only, so every connected receive (and so the scalar `read` of a
connected socket) keeps the frame. -/

namespace ProvableZdr.Gate.Proof.Boot.K2d
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open LinuxUser.Syscalls.Files LinuxUser.Syscalls.Socket LinuxUser.Syscalls.Socket.Message
open ProvableZdr.Gate.Contracts.Wire ProvableZdr.Gate.Contracts.Attempt

theorem SamePeers.trans {a b c : LinuxUser.SocketTable} (x : SamePeers a b) (y : SamePeers b c) :
    SamePeers a c := fun i => (y i).trans (x i)

structure SockFrame (k u : KernelData) : Prop where
  tables : u.fileTables = k.fileTables
  files : u.openFiles = k.openFiles
  current : u.current = k.current
  kvm : u.drivers.kvm = k.drivers.kvm
  peers : SamePeers k.sockets u.sockets
  nsm : u.drivers.nsmRequests = k.drivers.nsmRequests

theorem SockFrame.refl (k : KernelData) : SockFrame k k := ⟨rfl, rfl, rfl, rfl, SamePeers.refl _, rfl⟩

theorem SockFrame.trans {a b c : KernelData} (x : SockFrame a b) (y : SockFrame b c) : SockFrame a c :=
  ⟨y.tables.trans x.tables, y.files.trans x.files, y.current.trans x.current, y.kvm.trans x.kvm,
    x.peers.trans y.peers, y.nsm.trans x.nsm⟩

theorem SockFrame.of_read {k u : KernelData} (t : ReadTables k u) (s : u.sockets = k.sockets)
    (n : u.drivers.nsmRequests = k.drivers.nsmRequests) :
    SockFrame k u := ⟨t.descriptors, t.openFiles, t.current, t.kvm, by rw [s]; exact SamePeers.refl _, n⟩

/-! ## A scatter keeps the socket table -/

private theorem copyFilePages_sockets (k : KernelData) (id a n) :
    (k.copyFilePages id a n).sockets = k.sockets ∧ (k.copyFilePages id a n).drivers.nsmRequests = k.drivers.nsmRequests := by
  have go (k : KernelData) (page count) :
      (KernelData.copyFilePages.go id k page count).sockets = k.sockets ∧
        (KernelData.copyFilePages.go id k page count).drivers.nsmRequests = k.drivers.nsmRequests := by
    induction count generalizing k page with
    | zero => exact ⟨rfl, rfl⟩
    | succ n ih =>
      rw [KernelData.copyFilePages.go]
      repeat' first | exact ⟨rfl, rfl⟩ | split
      rw [(ih _ _).1, (ih _ _).2]
      cases cow : k.copyFilePage id page with
      | none => exact ⟨rfl, rfl⟩
      | some u =>
        simp only [Option.getD_some]
        unfold KernelData.copyFilePage at cow
        simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at cow
        obtain ⟨_, _, _, _, rfl⟩ := cow
        exact ⟨rfl, rfl⟩
  unfold KernelData.copyFilePages
  split <;> first | exact ⟨rfl, rfl⟩ | apply go

private theorem copyToUser_sockets {k u : KernelData} {a bytes} (copy : k.copyToUser a bytes = some u) :
    u.sockets = k.sockets ∧ u.drivers.nsmRequests = k.drivers.nsmRequests := by
  unfold KernelData.copyToUser at copy
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at copy
  obtain ⟨t, _, space, _, stored, _, rfl⟩ := copy
  exact copyFilePages_sockets k _ _ _

private def SR (k u : KernelData) : Prop :=
  ReadTables k u ∧ u.sockets = k.sockets ∧ u.drivers.nsmRequests = k.drivers.nsmRequests

private abbrev Tables (k : KernelData) {α : Type} (op : SysM α) : Prop :=
  ∀ {ctx last v}, SR k ctx.kernel → op.run ctx = .ok (v,last) → SR k last.kernel

private theorem seq {k α β} {op : SysM α} {f : α → SysM β} (first : Tables k op)
    (tail : ∀ v, Tables k (f v)) : Tables k (op >>= f) := by
  intro ctx last v before run
  obtain ⟨x,mid,one,two⟩ := run_bind_ok run
  exact tail x (first before one) two

private theorem ret {k α} (x : α) : Tables k (pure x) := by rintro _ _ _ before ⟨⟩; exact before

private theorem tables_of_read {k : KernelData} {α} {op : SysM α} (reads : KeepsKernel op) : Tables k op := by
  intro ctx last value before run
  rwa [reads ctx value last run]

private theorem inspect {k : KernelData} {α} {f : Context → SysM α}
    (next : ∀ ctx, SR k ctx.kernel → Tables k (f ctx)) : Tables k (get >>= f) := by
  intro ctx last v before run
  exact next ctx before before run

local macro "table_step" : tactic => `(tactic|
  (try dsimp only) <;> first
  | with_reducible exact tables_of_read KeepsKernel.readAnswer
  | with_reducible apply ret
  | (solve | rintro _ _ _ before ⟨⟩ <;> exact before)
  | with_reducible refine seq ?_ (fun _ => ?_)
  | split)

private theorem ended (k : KernelData) (addr bytes n full) : Tables k (writeUserBytesEnd addr bytes n full) := by
  have access (kind a count) : Tables k (checkUserAccess kind a count) := tables_of_read (checkUserAccess_keeps kind a count)
  have space : Tables k getAddressSpace := by unfold getAddressSpace; repeat' table_step
  have short (count reachable) : Tables k (checkShortCopyFault count reachable) := by
    unfold checkShortCopyFault; repeat' table_step
  have store {old new : KernelData} {a bs} (copy : old.copyToUser a bs = some new) (before : SR k old) :
      Tables k (setKernel new) := by
    rintro _ _ _ _ ⟨⟩
    exact ⟨before.1.trans (copyToUser_readTables copy), (copyToUser_sockets copy).1.trans before.2.1,
      (copyToUser_sockets copy).2.trans before.2.2⟩
  unfold writeUserBytesEnd
  dsimp only
  split <;> (try (apply seq (access _ _ _); intro _))
  all_goals
    apply inspect; intro ctx before
    apply seq space; intro sp
    try dsimp only
    split
    · split <;> first | apply ret | (rintro _ _ _ _ ⟨⟩)
    · split
      · rintro _ _ _ _ ⟨⟩
      · split
        · rename_i copied how
          apply seq (short _ _); intro _
          exact seq (store how before) (fun _ => ret _)
        · rintro _ _ _ _ ⟨⟩

theorem scatter_frame {ctx last buffers bytes count ok}
    (run : (Files.scatterWithCount buffers bytes count).run ctx = .ok (ok,last)) : SockFrame ctx.kernel last.kernel := by
  have loop {α β} (k : KernelData) (xs : List α) (b : β) (f : α → β → SysM (ForInStep β))
      (body : ∀ x acc, Tables k (f x acc)) : Tables k (forIn xs b f) := by
    induction xs generalizing b with
    | nil => exact ret _
    | cons x xs ih =>
      rw [List.forIn_cons]
      refine seq (body _ _) (fun next => ?_)
      cases next with
      | done => exact ret _
      | yield => apply ih
  suffices holds : Tables ctx.kernel (Files.scatterWithCount buffers bytes count) from
    (fun h => SockFrame.of_read h.1 h.2.1 h.2.2) (holds ⟨.refl _, rfl, rfl⟩ run)
  unfold Syscalls.Files.scatterWithCount
  repeat' first
    | with_reducible apply ended
    | with_reducible refine loop _ _ _ _ (fun _ _ => ?_)
    | table_step

/-! ## Queue steps -/

/-- The socket `id` is connected to `peer`. -/
def PeerAt (t : LinuxUser.SocketTable) (id : SocketId) (peer : LinuxUser.Socket.VsockAddress) : Prop :=
  (t.socket? id).map peerOf = some (some (true, peer))

theorem PeerAt.of_same {a b : LinuxUser.SocketTable} {id : SocketId} {peer : LinuxUser.Socket.VsockAddress} (same : SamePeers a b) (p : PeerAt a id peer) :
    PeerAt b id peer := (same id).trans p

/-- Peers and the NSM log kept. -/
def PN (k u : KernelData) : Prop := SamePeers k.sockets u.sockets ∧ u.drivers.nsmRequests = k.drivers.nsmRequests

theorem PN.refl (k : KernelData) : PN k k := ⟨SamePeers.refl _, rfl⟩

theorem PN.trans {a b c : KernelData} (x : PN a b) (y : PN b c) : PN a c :=
  ⟨x.1.trans y.1, y.2.trans x.2⟩

theorem PN.of_frame {a b : KernelData} (f : SockFrame a b) : PN a b := ⟨f.peers, f.nsm⟩

theorem queue_peers (k : KernelData) (id peer q rest) (at0 : PeerAt k.sockets id peer) :
    PN k (queuedState k id peer q rest) := by
  refine ⟨?_, rfl⟩
  change SamePeers k.sockets (k.sockets.modify id _)
  refine SamePeers.modify ?_
  intro s hs
  unfold PeerAt at at0
  rw [hs] at at0
  simp only [Option.map_some, Option.some.injEq] at at0
  rw [at0]
  simp [peerOf, LinuxUser.Socket.vsockState?]

theorem copied_peers {id peer q msg it ctx last rest after}
    (h : QueueCopied id peer q msg it ctx last rest after) (at0 : PeerAt ctx.kernel.sockets id peer) :
    PN ctx.kernel after.kernel := by
  cases h with
  | copy short count copy =>
    have f0 := scatter_frame copy
    have f1 : PN ctx.kernel _ := PN.of_frame f0
    exact f1.trans (queue_peers _ id peer q _ (at0.of_same f1.1))

theorem fault_peers {id peer q msg it ctx copied last rest after}
    (h : QueueFault id peer q msg it ctx copied last rest after) (at0 : PeerAt ctx.kernel.sockets id peer) :
    PN ctx.kernel after.kernel := by
  cases h with
  | fault short zero failed =>
    have f0 := scatter_frame failed
    exact PN.of_frame f0

private theorem wait_peers {ctx it out after}
    (ran : ((privconst% LinuxUser.Syscalls.Socket.Vsock LinuxUser.Syscalls.Socket.Vsock.waitFor)
      it (.receive it)).run ctx = .ok (out,after)) : PN ctx.kernel after.kernel := by
  change ((if it.flags &&& MSG_DONTWAIT != 0 then pure _ else getCurrentTask >>= _) : SysM Outcome).run ctx = _ at ran
  split at ran
  · cases ran; exact PN.refl _
  · obtain ⟨t,mid,task,rest⟩ := ProvableZdr.Gate.Contracts.Attempt.run_bind_ok ran
    obtain ⟨rfl,_⟩ := ProvableZdr.Gate.Contracts.Attempt.getCurrentTask_run task
    change ((if t.signalPending then pure _ else block _) : SysM Outcome).run mid = _ at rest
    split at rest
    · cases rest; exact PN.refl _
    · obtain ⟨rfl,tid,t,en,current,found,phase,written⟩ := ProvableZdr.Gate.Contracts.Attempt.block_run_frame rest
      rw [written]; exact PN.refl _

theorem receive_peers {ctx it id sock peer q out after} (connected : Connected ctx it id sock peer q)
    (resuming : Bool) (ran : (Vsock.receive it resuming).run ctx = .ok (out,after)) :
    PN ctx.kernel after.kernel := by
  have at0 : PeerAt ctx.kernel.sockets id peer := by
    unfold PeerAt
    rw [show ctx.kernel.sockets.socket? id = some sock from connected.socket]
    simp [peerOf, LinuxUser.Socket.vsockState?, connected.connection]
  by_cases queuedPath : (!resuming && q.closing) = false ∧
      (!resuming && sock.shutdown.read) = false ∧ it.remaining ≠ 0 ∧ q.received.isEmpty = false
  · rcases receive_queue_cases connected resuming queuedPath.1 queuedPath.2.1 queuedPath.2.2.1
      queuedPath.2.2.2 ran with ⟨last,rest,copies,_⟩ | ⟨copied,last,rest,fault,_⟩
    · exact copied_peers copies at0
    · exact fault_peers fault at0
  unfold Vsock.receive at ran
  change (vsockHeld it.file >>= _).run ctx = _ at ran
  rw [StateT.run_bind,connected.held,ok_bind] at ran
  dsimp only at ran
  split at ran
  · cases ran; exact PN.refl _
  split at ran
  · cases ran; exact PN.refl _
  split at ran
  · split at ran
    · cases ran; exact PN.refl _
    · exact wait_peers ran
  · simp_all

/-- What a connected receive keeps: the read tables (or PID 1's blocked phase only), the peers and
the NSM log. -/
theorem receive_frame {ctx it id sock peer q out after} (connected : Connected ctx it id sock peer q)
    (resuming : Bool) (ran : (Vsock.receive it resuming).run ctx = .ok (out,after)) :
    SockFrame ctx.kernel after.kernel ∧ ReceiveKernel it ctx.kernel after.kernel out := by
  have kern := (receive_kernel_checked connected resuming ran).2
  have pn := receive_peers connected resuming ran
  refine ⟨?_, kern⟩
  cases kern with
  | returned t => exact ⟨t.descriptors, t.openFiles, t.current, t.kvm, pn.1, pn.2⟩
  | blocked selected found phase written =>
    exact ⟨by rw [written]; rfl, by rw [written]; rfl, by rw [written]; rfl, by rw [written]; rfl, pn.1, pn.2⟩

/-! ## The scalar socket read -/

private theorem transfer_frame {ctx it id sock peer q out last} (connected : Connected ctx it id sock peer q)
    (run : (Transfer.receive it).run ctx = .ok (out,last)) :
    SockFrame ctx.kernel last.kernel := by
  obtain ⟨file,fd,target⟩ := connected.file
  have held : (heldSocket it.file).run ctx = .ok ((id,sock),ctx) := by
    simp only [heldSocket,StateT.run_bind,StateT.run_get,pure_bind,fd,target,OpenTarget.testSocket,connected.socket,
      StateT.run_pure]
    rfl
  unfold Transfer.receive at run
  rw [StateT.run_bind,held,ok_bind] at run
  dsimp only at run
  split at run
  · first | contradiction | cases run | simp at run
  · exact (receive_frame connected false run).1

theorem scalar_read_frame {ctx last : Context} {args : Read.Arguments} {out}
    (socket : ConnectedReadFd ctx.kernel args.descriptor.toNat)
    (run : (Read.execute args).run ctx = .ok (out,last)) : SockFrame ctx.kernel last.kernel := by
  obtain ⟨table,entry,opened,id,sock,peer,q,tableAt,fd,file,target,found,connected⟩ := socket
  let d : DescriptorContext ctx.kernel table := ⟨args.descriptor.toNat,entry,opened,fd,file⟩
  have lookup := LinuxUserProofs.VM.descriptorContext_run ctx.kernel table args.descriptor.toNat entry opened ctx fd file
  have tab : getFileTable.run ctx = .ok (table,ctx) := by simp [getFileTable,StateT.run_bind,tableAt]; rfl
  simp only [Read.execute,StateT.run_bind,StateT.run_get,pure_bind,tab,ok_bind] at run
  cases spaceAt : ctx.kernel.currentSpace? with
  | none =>
    have noSpace : getAddressSpace.run ctx = .error .currentSpaceMissing := by
      simp [getAddressSpace,StateT.run_bind,StateT.run_get,pure_bind,spaceAt]; rfl
    rw [noSpace] at run; contradiction
  | some space =>
    have spaceRead : getAddressSpace.run ctx = .ok (space,ctx) := by simp [getAddressSpace,StateT.run_bind,spaceAt]; rfl
    rw [spaceRead,ok_bind] at run
    change (descriptorContext? ctx.kernel table args.descriptor.toNat).run ctx = .ok (some d,ctx) at lookup
    simp only [lookup,ok_bind] at run
    change d.openFile.target = .socket id at target
    by_cases readable : d.openFile.Readable
    · by_cases range : AddressSpace.isUserRange args.buffer.toNat args.count.toNat = true
      · have checked : (checkRead "read" d args.buffer.toNat args.count.toNat).run ctx =
            .ok (.ok ⟨⟨readable⟩,range⟩,ctx) := by
          simp [checkRead,OpenFile.readable?,readable,transferSupport,target,range]; rfl
        simp only [StateT.run_bind,checked,ok_bind,FileOperations.read] at run
        split at run <;> simp_all only [reduceCtorEq]
        split at run
        · cases run; exact SockFrame.refl _
        · let it := Stream.scalar entry.openFileId (Socket.Message.effectiveFlags opened 0) args.buffer
              (min args.count.toNat maxRwCount)
          have stream : Connected ctx it id sock peer q := ⟨⟨opened,file,by assumption⟩,found,connected⟩
          exact transfer_frame stream run
      · have bad : (checkRead "read" d args.buffer.toNat args.count.toNat).run ctx =
            .ok (.error Errno.EFAULT.result,ctx) := by
          simp [checkRead,OpenFile.readable?,readable,transferSupport,target,range]; rfl
        simp only [StateT.run_bind,bad,ok_bind] at run
        cases run; exact SockFrame.refl _
    · have bad : (checkRead "read" d args.buffer.toNat args.count.toNat).run ctx =
          .ok (.error Errno.EBADF.result,ctx) := by simp [checkRead,OpenFile.readable?,readable]; rfl
      simp only [StateT.run_bind,bad,ok_bind] at run
      cases run; exact SockFrame.refl _

private theorem grown_connected {k fd} (before : ConnectedReadFd k fd) (id start count permissions kind) :
    ConnectedReadFd (StackGrowth.grow k id start count permissions kind) fd := by
  unfold StackGrowth.grow
  split <;> exact before

private theorem grow_frame (k : KernelData) (id start count permissions kind) :
    SockFrame k (StackGrowth.grow k id start count permissions kind) := by
  unfold StackGrowth.grow
  split <;> exact ⟨rfl, rfl, rfl, rfl, SamePeers.refl _, rfl⟩

private theorem growing_read_frame {ctx last : Context} {args : Syscalls.Files.Read.Arguments} {out}
    (before : ConnectedReadFd ctx.kernel args.descriptor.toNat)
    (run : (growingStacks (Syscalls.Files.Read.execute args)).run ctx = .ok (out,last)) :
    SockFrame ctx.kernel last.kernel := by
  unfold growingStacks at run
  dsimp only [StateT.run] at run
  generalize fuelEq : ctx.answers.length + 1 = fuel at run
  generalize kernelEq : ctx.kernel = k at run before ⊢
  generalize answersEq : ctx.answers = answers at run
  clear fuelEq kernelEq answersEq
  induction fuel generalizing k answers with
  | zero => contradiction
  | succ fuel ih =>
    conv at run => lhs; whnf
    split at run
    · dsimp only at run
      split at run <;> try contradiction
      exact (grow_frame ..).trans (ih _ (grown_connected before ..) _ run)
    · rename_i out' mid body
      cases run
      exact scalar_read_frame (last := mid) (ctx := {ctx with kernel := k, answers := answers, failedGrowths := some []}) before body
    · contradiction

/-- The SYS_read catalog entry on a connected socket descriptor keeps the frame. -/
theorem read_frame {k raw answers cpu r}
    (fd : ConnectedReadFd k (raw.arg1.setWidth 32).toNat) (noKvm : LinuxUserProofs.VM.NoKvm k)
    (run : Syscalls.execute k 0 raw answers cpu = .ok r) : SockFrame k r.kernel := by
  have route : catalog.lookup 0 = some (fun a => growingStacks (Syscalls.Files.Read.execute
    (Syscalls.Files.Read.Arguments.decode a))) := rfl
  obtain ⟨last,body,_,_,driver⟩ := ProvableZdr.Gate.Proof.Cleanup.OpenEvents.dispatch_outcome_release route run
  have fr := growing_read_frame fd body
  rw [driver (ProvableZdr.Gate.Contracts.Attempt.noKvm_of_tables noKvm fr.files fr.kvm)]
  exact fr

end ProvableZdr.Gate.Proof.Boot.K2d
