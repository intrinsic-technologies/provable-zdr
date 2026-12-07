import ProvableZdr.Gate.Proof.Machine.Extra.IoVectorFormation
import ProvableZdr.Gate.Proof.Machine.Extra.WaitFormation
import ProvableZdr.Gate.Proof.Machine.ParentReadFirst
import ProvableZdr.Gate.Proof.Pid1Prov.ReadSpanIssue

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.IoFormation
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open LinuxUser.Syscalls.Files LinuxUser.Syscalls.Socket Contracts.Attempt Walk Transfers

variable {n : HandlerNo} {h} {s : KernelState} {w tid} {c : KernelData.PendingSyscall s.external tid}
    {a b : Context} {t : Task} {wait : Wait}

theorem BodyAt.targets (site : BodyAt n (h := h) (w := w) c a b t wait) : CallerTargets a.kernel :=
  site.growth.induct_state (KernelFrame.callerTargets site.machine c)
    (fun _ id st count m _ old => old.grow id st count m.permissions m.kind)

theorem BodyAt.vsocks (site : BodyAt n (h := h) (w := w) c a b t wait) : OnlyVsockSockets a.kernel := by
  have eq := congrArg KernelData.sockets (CopyGrowth.kernel_after_growth site.growth)
  simpa only [OnlyVsockSockets,KernelData.socket?,eq] using site.machine.sockets

theorem BodyAt.saved {p : Wait → Prop} (site : BodyAt n (h := h) (w := w) c a b t wait)
    (installed : ∃ id task e reason, b.kernel.current = some id ∧ b.kernel.task? id = some task ∧
      task.phase = .blocked e reason ∧ p reason) : p wait := by
  obtain ⟨id,task,e,reason,selected,row,phase,holds⟩ := installed
  cases Option.some.inj ((site.rows.current.trans (pendingSyscall_lookup c).1).symm.trans selected)
  cases Option.some.inj (site.row.symm.trans row)
  cases site.phase.symm.trans phase
  exact holds

private theorem blockingReadFlag {ctx last : Context} {file opened id addr count}
    (ran : (Pipe.read file opened id addr count).run ctx = .ok (.blocked,last)) :
    opened.hasFlag OpenFlags.O_NONBLOCK = false := by
  cases flag : opened.hasFlag OpenFlags.O_NONBLOCK with
  | false => rfl
  | true =>
    have pass (buffers : List UserBuffer) (size : Nat) : BlockEntry.NeverBlocks
        ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.readPass) file opened id buffers size true) := by
      run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
        `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.readPass))))
      repeat' (try simp only [flag,ite_true]) <;> first | (rintro _ _ ⟨⟩; done) | nonblocking_step
    have never : BlockEntry.NeverBlocks (Pipe.read file opened id addr count) := by
      unfold Pipe.read
      run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
        `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.readIterator))))
      repeat' first | with_reducible apply pass | nonblocking_step
    exact (never ran).elim

private abbrev iterFor (raw : RawArguments) (file : OpenFileId) (opened : OpenFile) : SocketTransfer :=
  Stream.scalar file (Message.effectiveFlags opened 0) raw.arg2 (min raw.arg3.toNat maxRwCount)

/-- Only the pipe and VSOCK methods can park a scalar reader. The checked
buffer and the successful method run refer to the descriptor actually selected. -/
private theorem readMethods (site : BodyAt .read (h := h) (w := w) c a b t wait) :
    let raw := Engine.syscallArguments c.entry.context
    ∃ (table : FileTable) (d : DescriptorContext a.kernel table) (start : Context),
      a.kernel.currentFileTable? = some table ∧ start.kernel = a.kernel ∧
      Nonempty (ReadBuffer d raw.arg2.toNat raw.arg3.toNat) ∧
      ((∃ p, d.openFile.target = .pipe p ∧
          (Pipe.read d.entry.openFileId d.openFile p raw.arg2 raw.arg3).run start = .ok (.blocked,b)) ∨
       (∃ sid, d.openFile.target = .socket sid ∧
          (Transfer.receive (iterFor raw d.entry.openFileId d.openFile)).run start = .ok (.blocked,b))) := by
  let raw := Engine.syscallArguments c.entry.context
  have run : (Read.execute (.decode raw)).run a = .ok (.blocked,b) := site.run
  unfold Read.execute at run
  have tail := Transfers.run_get_bind run
  dsimp only at tail
  obtain ⟨table,sp,d,mid,tab,_,same,checked⟩ :=
    (privconst% ProvableZdr.Gate.Proof.Machine.ChildReadHandler ProvableZdr.Gate.Proof.ChildFds.read_front)
      tail (fun _ _ => BlockEntry.NeverBlocks.returns _)
  obtain ⟨access,start,test,method⟩ := run_bind_ok checked
  have kernel := (checkedRead _ _ _ _ test).trans same
  cases access with
  | error _ => cases method
  | ok access =>
    refine ⟨table,d,start,tab,kernel,⟨access⟩,?_⟩
    have targets := site.targets table d.descriptor d.entry d.openFile tab d.descriptorPresent d.openFilePresent
    change (FileOperations.read d sp raw.arg2 raw.arg3 access).run start = .ok (.blocked,b) at method
    have noFile : BlockEntry.NeverBlocks (Read.executeFile d sp raw.arg2 raw.arg3) := by
      unfold Read.executeFile
      repeat' nonblocking_step
    unfold FileOperations.read at method
    split at method <;> first
      | exact (noFile method).elim
      | exact .inr ⟨_,by assumption,method⟩
      | (split at method <;> first | (cases method; done) | exact .inr ⟨_,by assumption,method⟩)
      | exact (targets.1 _ (by assumption)).elim
      | exact (targets.2.1 _ (by assumption)).elim
      | exact (targets.2.2 _ (by assumption)).elim
      | exact .inl ⟨_,by assumption,method⟩
      | (cases method; done)
      | skip
    all_goals
      refine BlockEntry.NeverBlocks.elim ?_ method
      first | unfold DriverFile.transferGap | skip
      repeat' nonblocking_step

private theorem readAtPipe (site : BodyAt .read (h := h) (w := w) c a b t wait)
    {table} (d : DescriptorContext a.kernel table) {start : Context} (tab : a.kernel.currentFileTable? = some table)
    (same : start.kernel = a.kernel) {p}
    (run : (Pipe.read d.entry.openFileId d.openFile p (Engine.syscallArguments c.entry.context).arg2
      (Engine.syscallArguments c.entry.context).arg3).run start = .ok (.blocked,b)) :
    (∃ addr count, wait = .pipeRead d.entry.openFileId addr count) ∧ ParkFacts s tid c.entry b.kernel t wait := by
  have args := site.saved (pipe_read_formed _ _ _ site.number run)
  have flag := blockingReadFlag run
  obtain ⟨id,old,e,reason,cur,prior,_,shape,update⟩ := ChildFds.pipe_read_parked _ _ _ _ _ run
  have chosen := site.growth.quiet.current.trans (pendingSyscall_lookup c).1
  obtain rfl : tid = id := Option.some.inj (chosen.symm.trans (same ▸ cur))
  have row := site.row
  rw [update,task?_setTask,ite_eq_left rfl] at row
  obtain rfl := Option.some.inj row
  cases site.phase
  rcases shape with ⟨addr,count,rfl⟩ | ⟨bs,count,rfl⟩
  · refine ⟨⟨_,_,rfl⟩,?_,trivial,?_⟩
    · intro file mem
      obtain rfl := List.mem_singleton.mp mem
      obtain ⟨f,hit,status,_⟩ := site.descriptions.kept _ _ (site.inputFile d tab).2
      exact ⟨f,hit,fun _ _ => by simpa only [OpenFile.hasFlag,status] using flag⟩
    · intro scope
      have parent : tid = pid1 := by
        apply Classical.byContradiction
        intro child
        have gate := scope.resolve_left child
        have bad := gateIoIsWrite site.machine c child gate (by rw [site.number]; decide)
        rw [site.number] at bad
        contradiction
      subst tid
      obtain ⟨_,src,_⟩ := pendingSyscall_lookup c
      have tables := congrArg KernelData.tasks (CopyGrowth.kernel_after_growth site.growth)
      have oldRow : s.external.task? pid1 = some old := by
        simpa only [KernelData.task?,same,tables] using prior
      have sp := site.inv.endpoint.refined.machine.images.taskSpace _ oldRow
      refine ⟨⟨?_,?_⟩,fun no => (no rfl).elim,fun _ => args⟩
      · obtain ⟨off,_,bound⟩ := args.2.1 _ List.mem_cons_self
        dsimp only at bound
        omega
      · intro buf mem off len bound
        rw [update]
        change start.kernel.pastEndStop? old.space .write _ _ = none
        rw [same,sp]
        exact growth_no_past_end site.inv site.growth _ _
  · exact args.elim

open Contracts.Wire in
private theorem parkedReceive {ctx last : Context} {it : SocketTransfer}
    (run : (Vsock.receive it false).run ctx = .ok (.blocked,last)) :
    (∃ id sock peer q, Connected ctx it id sock peer q) ∧
      0 < it.remaining ∧ it.flags &&& Message.MSG_DONTWAIT = 0 := by
  have body := run
  unfold Vsock.receive at body
  change (vsockHeld it.file >>= _).run ctx = _ at body
  obtain ⟨⟨id,sock,st⟩,mid,got,rest⟩ := run_bind_ok body
  obtain ⟨rfl,file,row,state⟩ := (privconst% ProvableZdr.Gate.Proof.Machine.ParentSocketRead
    ProvableZdr.Gate.Proof.vsockHeld_lookup) got
  cases st <;> try (cases rest; done)
  rename_i peer q
  have connected : Connected mid it id sock peer q := ⟨file,row,state⟩
  refine ⟨⟨_,_,_,_,connected⟩,?_⟩
  simp only [Bool.not_false,Bool.true_and] at rest
  split at rest <;> try (cases rest; done)
  rename_i live
  split at rest <;> try (cases rest; done)
  rename_i reading
  have room : it.remaining ≠ 0 := by intro zero; simp [zero] at reading
  refine ⟨Nat.pos_of_ne_zero room,?_⟩
  split at rest
  · split at rest <;> try (cases rest; done)
    change ((if it.flags &&& Message.MSG_DONTWAIT != 0 then pure _ else _) : SysM Outcome).run mid = _ at rest
    split at rest <;> try (cases rest; done)
    rename_i flag
    simpa only [bne_iff_ne,Decidable.not_not] using flag
  · rename_i queued
    have opened : (!false && q.closing) = false := by simpa using live
    have canRead : (!false && sock.shutdown.read) = false := by
      simpa using (show sock.shutdown.read = false by simpa [room] using reading)
    have nonempty : q.received.isEmpty = false := Bool.eq_false_iff.mpr queued
    rcases receive_queue_cases connected false opened canRead room nonempty run with
      ⟨_,_,_,bad⟩ | ⟨_,_,_,_,bad⟩ <;> cases bad

/-- A scalar read that parks on an AF_VSOCK socket: the socket is connected, the request is
positive and blocking, and the kernel update is the recorded receive wait. -/
private theorem transferReceivePark {ctx last : Context} {it : SocketTransfer}
    (sockets : OnlyVsockSockets ctx.kernel)
    (run : (Transfer.receive it).run ctx = .ok (.blocked,last)) :
    ((∃ id sock peer q, Contracts.Wire.Connected ctx it id sock peer q) ∧
      0 < it.remaining ∧ it.flags &&& Message.MSG_DONTWAIT = 0) ∧
      Contracts.Wire.ReceiveKernel it ctx.kernel last.kernel .blocked := by
  unfold Transfer.receive at run
  obtain ⟨⟨id,sock⟩,mid,held,rest⟩ := run_bind_ok run
  obtain ⟨rfl,st,kind⟩ := (privconst% ProvableZdr.Gate.Proof.ReplyCatalogBlockEntry
    ProvableZdr.Gate.Proof.BlockEntry.held_kind) _ sockets held
  dsimp only at rest
  -- lean-x86: `protocolState` has the one `.vsock` case, which `dsimp` may already reduce.
  try rw [kind] at rest
  try dsimp only at rest
  split at rest
  · first | cases rest | (obtain ⟨_,_,thrown,_⟩ := run_bind_ok rest; cases thrown)
  · exact ⟨parkedReceive rest,vsock_receive_kernel false rest⟩

private theorem recvUpdate {it start} (site : BodyAt .read (h := h) (w := w) c a b t wait)
    (same : start.kernel = a.kernel)
    (run : (Transfer.receive it).run start = .ok (.blocked,b)) :
    wait = .socket (.vsock (.receive it)) ∧
      ∃ old, a.kernel.task? tid = some old ∧ t.space = old.space ∧ b.kernel = a.kernel.setTask tid t := by
  have effect := (transferReceivePark (same ▸ site.vsocks) run).2
  cases effect with
  | @blocked _ old _ sel found phase update =>
    have cur := site.growth.quiet.current.trans (pendingSyscall_lookup c).1
    cases Option.some.inj (cur.symm.trans (same ▸ sel))
    have row := site.row
    rw [update,task?_setTask,ite_eq_left rfl] at row
    cases Option.some.inj row
    cases site.phase
    exact ⟨rfl,old,same ▸ found,rfl,same ▸ update⟩

theorem readClassifies : Classifies .read := by
  intro h s w tid c a b t wait site
  obtain ⟨_,d,start,tab,same,_,methods⟩ := readMethods site
  rcases methods with ⟨p,_,run⟩ | ⟨sid,_,run⟩
  · obtain ⟨addr,count,rfl⟩ := (readAtPipe site d tab same run).1
    exact .readPipe ..
  · rw [(recvUpdate site same run).1]
    exact .readReceive ..

theorem readPipe {file addr count} : CaseAt .read (.pipeRead file addr count) := by
  intro h s w tid c a b t site
  obtain ⟨_,d,start,tab,same,_,methods⟩ := readMethods site
  rcases methods with ⟨p,_,run⟩ | ⟨sid,_,run⟩
  · exact (readAtPipe site d tab same run).2
  · cases (recvUpdate site same run).1

open Contracts.Wire

/-- A socket wait stores a live connected descriptor and retains its original
scalar read buffer. The bound on live socket IDs comes from the source stop field. PID 1's
read buffer lies in its BSS (`span`, from `Pid1Prov.pendingReadSpan` at the source). -/
theorem readReceiveAt {it} (site : BodyAt .read (h := h) (w := w) c a b t (.socket (.vsock (.receive it))))
    (bounded : SocketIdsBelowNext s.external)
    (span : tid = pid1 → Pid1Prov.BssSpan (Engine.syscallArguments c.entry.context).arg2.toNat
      (Engine.syscallArguments c.entry.context).arg3.toNat) :
    ParkFacts s tid c.entry b.kernel t (.socket (.vsock (.receive it))) := by
  obtain ⟨_,d,start,tab,same,⟨access⟩,methods⟩ := readMethods site
  rcases methods with ⟨p,_,run⟩ | ⟨sid,target,run⟩
  · obtain ⟨_,_,bad⟩ := (readAtPipe site d tab same run).1
    cases bad
  obtain ⟨shape,old,oldRow,space,update⟩ := recvUpdate site same run
  cases shape
  let raw := Engine.syscallArguments c.entry.context
  let saved := iterFor raw d.entry.openFileId d.openFile
  obtain ⟨⟨⟨id,sock,peer,q,connected⟩,room,flags⟩,_⟩ := transferReceivePark (same ▸ site.vsocks) run
  obtain ⟨opened,live,kind⟩ := connected.file
  change start.kernel.openFiles.openFiles.get? d.entry.openFileId = some opened at live
  rw [same] at live
  cases Option.some.inj (d.openFilePresent.symm.trans live)
  cases target.symm.trans kind
  have sockRow : a.kernel.socket? sid = some sock := same ▸ connected.socket
  have socks := congrArg KernelData.sockets (CopyGrowth.kernel_after_growth site.growth)
  have bound := bounded sid sock (by simpa only [KernelData.socket?,socks] using sockRow)
  have below : sid < b.kernel.sockets.nextSocket := by rw [update]; change sid < a.kernel.sockets.nextSocket; rwa [socks]
  have fileLast : b.kernel.openFiles.openFiles[d.entry.openFileId]? = some d.openFile := by
    rw [update,← Std.TreeMap.get?_eq_getElem?]; exact d.openFilePresent
  have atSocket : b.kernel.sockets.socket? sid = some sock := by rw [update]; exact sockRow
  have ws : b.kernel.sockets.waitSocket? b.kernel.openFiles d.entry.openFileId = some sock := by
    unfold SocketTable.waitSocket?
    simp [fileLast,access.readable.1,target,below,atSocket,guard]
  refine ⟨?_,?_,?_⟩
  · intro file mem
    have only : file ∈ [d.entry.openFileId] := mem
    obtain rfl := List.mem_singleton.mp only
    exact ⟨d.openFile,by rwa [Std.TreeMap.get?_eq_getElem?],fun _ eq => by rw [target] at eq; cases eq⟩
  · have range := access.inUserRange
    change AddressSpace.isUserRange raw.arg2.toNat raw.arg3.toNat = true at range
    have capped : AddressSpace.isUserRange raw.arg2.toNat (min raw.arg3.toNat maxRwCount) = true := by
      simp only [AddressSpace.isUserRange,Bool.and_eq_true,decide_eq_true_eq] at range ⊢
      exact ⟨range.1,Nat.le_trans (Nat.min_le_left ..) range.2⟩
    change 0 < min raw.arg3.toNat maxRwCount at room
    change (Message.effectiveFlags d.openFile 0) &&& Message.MSG_DONTWAIT = 0 at flags
    change b.kernel.sockets.socketWaitValid b.kernel.openFiles b.kernel.nextPidIdentity (.vsock (.receive saved)) = true
    simp [SocketTable.socketWaitValid,SocketTransfer.valid,saved,Stream.scalar,
      capped,room,ws,flags,LinuxUser.Socket.vsockState?,connected.connection]
    all_goals first | decide | exact flags | exact ⟨by decide,flags⟩
  · intro scope
    have parent : tid = pid1 := by
      apply Classical.byContradiction
      intro child
      have bad := gateIoIsWrite site.machine c child (scope.resolve_left child) (by rw [site.number]; decide)
      rw [site.number] at bad
      contradiction
    subst tid
    have tables := congrArg KernelData.tasks (CopyGrowth.kernel_after_growth site.growth)
    have before : s.external.task? pid1 = some old := by simpa only [KernelData.task?,tables] using oldRow
    have sp := site.inv.endpoint.refined.machine.images.taskSpace _ before
    refine ⟨⟨⟨Nat.zero_add _ ▸ Nat.min_le_right ..,?_⟩,?_⟩,fun no => (no rfl).elim,fun _ => ⟨site.number,?_⟩⟩
    · intro buf mem off len size
      rw [update,space,sp]
      exact growth_no_past_end site.inv site.growth _ _
    · exact ⟨raw.arg2.toNat,rfl,fun i lt => (span rfl).2 i (Nat.lt_of_lt_of_le lt (Nat.min_le_left ..))⟩
    · intro buf mem
      obtain rfl := List.mem_singleton.mp mem
      exact ⟨0,by simp,by simp⟩

end ProvableZdr.Gate.Proof.Extra.KernelStop.IoFormation
