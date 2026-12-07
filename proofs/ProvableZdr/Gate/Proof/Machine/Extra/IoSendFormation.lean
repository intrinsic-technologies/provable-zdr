import ProvableZdr.Gate.Proof.Machine.Extra.IoWritePages

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.IoFormation
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open LinuxUser.Syscalls.Files LinuxUser.Syscalls.Socket Contracts.Attempt Contracts.Wire Walk Transfers

/-- Each emitted packet consumes at most the remaining bytes. -/
inductive Advanced (initial : SocketTransfer) : SocketTransfer → Prop where
  | start : Advanced initial initial
  | step {it n} : Advanced initial it → n ≤ it.remaining → Advanced initial (Contracts.Wire.advance it n)

private def SendPark (initial : SocketTransfer) (w : Wait) : Prop :=
  ∃ it, w = .socket (.vsock (.send it)) ∧ Advanced initial it ∧
    0 < it.remaining ∧ it.flags &&& Message.MSG_DONTWAIT = 0

private abbrev Acc := Option Outcome × SocketTransfer × Nat
private abbrev Gives := @((privconst% ProvableZdr.Gate.Proof.Machine.Extra.VsockRetryFile ProvableZdr.Gate.Proof.Extra.KernelStop.Gives))
private abbrev Finished := @((privconst% ProvableZdr.Gate.Proof.Machine.Extra.VsockRetryFile ProvableZdr.Gate.Proof.Extra.KernelStop.Finished))
private abbrev ret := @((privconst% ProvableZdr.Gate.Proof.Machine.Extra.VsockRetryFile ProvableZdr.Gate.Proof.Extra.KernelStop.Gives.ret))
private abbrev bindG := @((privconst% ProvableZdr.Gate.Proof.Machine.Extra.VsockRetryFile ProvableZdr.Gate.Proof.Extra.KernelStop.Gives.bind))

private def Progress (it : SocketTransfer) (a : Acc) := Advanced it a.2.1 ∧ a.1 ≠ some .blocked

private theorem afterRange {it shape} (r : Std.Legacy.Range) (z : Acc) (f : Nat → Acc → SysM (ForInStep Acc))
    (cont : Acc → SysM Outcome) (start : Progress it z)
    (each : ∀ i a, Progress it a → Gives (Finished (Progress it)) (f i a))
    (next : ∀ a, Progress it a → WaitInstalled shape (cont a)) : WaitInstalled shape (forIn r z f >>= cont) := by
  intro c last run
  obtain ⟨out,mid,first,tail⟩ := run_bind_ok run
  rw [Std.Legacy.Range.forIn_eq_forIn_range'] at first
  exact next out ((privconst% ProvableZdr.Gate.Proof.Machine.Extra.VsockRetryFile
    ProvableZdr.Gate.Proof.Extra.KernelStop.Gives.loop) _ _ _ start each first) tail

private theorem waiting {initial it} (moved : Advanced initial it) (positive : 0 < it.remaining) :
    WaitInstalled (SendPark initial) ((privconst% LinuxUser.Syscalls.Socket.Vsock LinuxUser.Syscalls.Socket.Vsock.waitFor) it (.send it)) := by
  intro a b run
  change ((if it.flags &&& Message.MSG_DONTWAIT != 0 then pure _ else getCurrentTask >>= _) : SysM Outcome).run a = _ at run
  split at run <;> try (cases run; done)
  rename_i noFlag
  obtain ⟨task,mid,_,tail⟩ := run_bind_ok run
  change ((if task.signalPending then pure _ else block _) : SysM Outcome).run mid = _ at tail
  split at tail <;> try (cases tail; done)
  apply WaitInstalled.block (shape := SendPark initial) _ _ tail
  exact ⟨it,rfl,moved,positive,by simpa only [bne_iff_ne,Decidable.not_not] using noFlag⟩

private theorem sendProgress (it : SocketTransfer) : WaitInstalled (SendPark it) (Vsock.send it) := by
  have broken (n flags) : BlockEntry.NeverBlocks (Stream.brokenPipe n flags) :=
    (privconst% ProvableZdr.Gate.Proof.ReplyCatalogBlockEntry ProvableZdr.Gate.Proof.BlockEntry.brokenNever) n flags
  have nonblock {out : Outcome} (ok : out ≠ .blocked) : WaitInstalled (SendPark it) (pure out) := by
    intro c last ran; cases ran; exact (ok rfl).elim
  have brokenTail (n flags) : WaitInstalled (SendPark it) (Stream.brokenPipe n flags >>= fun o => pure o) := by
    intro c last ran
    obtain ⟨v,mid,first,tail⟩ := run_bind_ok ran
    cases tail; exact (broken n flags first).elim
  have start (space : Nat) : Progress it (none,it,space) := ⟨.start,by intro eq; cases eq⟩
  unfold Vsock.send
  repeat' (try dsimp only) <;> first
    | with_reducible apply WaitInstalled.impossible (BlockEntry.NeverBlocks.returns _)
    | with_reducible apply WaitInstalled.impossible (broken ..)
    | with_reducible apply brokenTail
    | with_reducible refine afterRange _ _ _ _ (start _) (fun i a valid => ?_) (fun a valid => ?_)
    | (apply ret; exact ⟨Advanced.step valid.1 (Nat.le_trans (Nat.min_le_right ..) (Nat.min_le_left ..)),by intro eq; cases eq⟩)
    | (apply ret; exact ⟨valid.1,by intro bad; contradiction⟩)
    | with_reducible refine bindG (fun _ => ?_)
    | (apply waiting valid.1; apply Nat.pos_of_ne_zero; simpa only [beq_iff_eq] using (show ¬ (a.2.1.remaining == 0) = true by assumption))
    | (apply nonblock; intro eq; subst_vars; exact valid.2 (by simp_all))
    | with_reducible refine WaitInstalled.ite _ _ _ (fun _ => ?_) (fun _ => ?_)
    | with_reducible refine WaitInstalled.bind (fun _ => ?_)
    | split
  all_goals first
    | exact nonblock ((privconst% ProvableZdr.Gate.Proof.Machine.Extra.VsockRetryFile ProvableZdr.Gate.Proof.Extra.KernelStop.stopped_ne) _ _)
    | (apply ret; constructor
       · exact valid.1
       · intro eq
         first | cases eq | exact ((privconst% ProvableZdr.Gate.Proof.Machine.Extra.VsockRetryFile ProvableZdr.Gate.Proof.Extra.KernelStop.stopped_ne) _ _ (Option.some.inj eq)).elim)

private theorem sendConnected {a b it} (run : (Vsock.send it).run a = .ok (.blocked,b)) :
    ∃ id sock peer q, Connected a it id sock peer q := by
  unfold Vsock.send at run
  obtain ⟨⟨id,sock,st⟩,mid,got,rest⟩ := run_bind_ok run
  obtain ⟨rfl,file,row,state⟩ := (privconst% ProvableZdr.Gate.Proof.Machine.ParentSocketRead
    ProvableZdr.Gate.Proof.vsockHeld_lookup) got
  cases st <;> first | (cases rest; done) | exact ⟨id,sock,_,_,⟨file,row,state⟩⟩

private theorem transferSendPark {a b : Context} {it : SocketTransfer} (only : OnlyVsockSockets a.kernel)
    (run : (Transfer.send it).run a = .ok (.blocked,b)) :
    (∃ id sock peer q, Connected a it id sock peer q) ∧
    ∃ tid t e w, b.kernel.current = some tid ∧ b.kernel.task? tid = some t ∧ t.phase = .blocked e w ∧ SendPark it w := by
  unfold Transfer.send at run
  obtain ⟨⟨id,sock⟩,mid,held,rest⟩ := run_bind_ok run
  obtain ⟨rfl,st,kind⟩ := (privconst% ProvableZdr.Gate.Proof.ReplyCatalogBlockEntry
    ProvableZdr.Gate.Proof.BlockEntry.held_kind) _ only held
  dsimp only at rest
  -- lean-x86: `protocolState` has the one `.vsock` case, which `dsimp` may already reduce.
  try rw [kind] at rest
  try dsimp only at rest
  split at rest
  · first | cases rest | (obtain ⟨_,_,thrown,_⟩ := run_bind_ok rest; cases thrown)
  · obtain ⟨i,sk,p,q,conn⟩ := sendConnected rest
    exact ⟨⟨i,sk,p,q,conn⟩,sendProgress it rest⟩

private theorem Advanced.scalar {raw file opened it} (advanced : Advanced (writeIter raw file opened) it) :
    it.file = file ∧ it.completed + it.remaining = min raw.arg3.toNat maxRwCount ∧
    it.remaining = (it.buffers.map (·.length)).sum ∧ ReadSlices raw it.buffers := by
  induction advanced with
  | start =>
    refine ⟨rfl,Nat.zero_add _,by simp [writeIter,Stream.scalar],?_⟩
    intro b mem
    obtain rfl := List.mem_singleton.mp mem
    exact ⟨0,by simp,by simp⟩
  | @step before n _ small prev =>
    obtain ⟨file,total,length,slices⟩ := prev
    refine ⟨file,?_,?_,slices.advance n⟩
    · change before.completed + n + (before.remaining-n) = _
      omega
    · change before.remaining - n = Procs.Retry.Write.length (Files.advanceBuffers before.buffers n)
      rw [Procs.Retry.Write.advance_length,length]

private theorem slicesRange {raw bs} (within : ReadSlices raw bs)
    (full : AddressSpace.isUserRange raw.arg2.toNat raw.arg3.toNat = true) :
    bs.all (fun b => AddressSpace.isUserRange b.address b.length) = true := by
  apply List.all_eq_true.mpr
  intro b mem
  obtain ⟨off,atByte,size⟩ := within b mem
  simp only [AddressSpace.isUserRange,Bool.and_eq_true,decide_eq_true_eq] at full ⊢
  omega

theorem writeSendAt {h} {s : KernelState} {w tid} {c : KernelData.PendingSyscall s.external tid} {a b t it}
    (site : BodyAt .write (h := h) (w := w) c a b t (.socket (.vsock (.send it))))
    (sockets : IoSockets (Engine.syscallArguments c.entry.context) s.external b.kernel)
    (bounded : SocketIdsBelowNext s.external)
    (spaces : (tid = pid1 ∨ childExecutable s tid ≠ some 4) → FileFree c.task.space s.external)
    (target : tid ≠ pid1 → childExecutable s tid ≠ some 4 → ∀ f,
      descriptorFile? s tid ((Engine.syscallArguments c.entry.context).arg1.setWidth 32).toNat = some f →
      ∀ sid, f.target ≠ .socket sid) : ParkFacts s tid c.entry b.kernel t (.socket (.vsock (.send it))) := by
  obtain ⟨_,d,start,tab,fd,same,⟨access⟩,methods⟩ := writeMethods site
  rcases methods with ⟨p,_,run⟩ | ⟨sid,socket,run⟩
  · obtain ⟨_,_,_,bad⟩ := site.saved (scalar_pipe_write_formed _ _ _ _ _ run)
    cases bad
  obtain ⟨⟨id,sock,peer,q,connected⟩,installed⟩ := transferSendPark (same ▸ site.vsocks) run
  obtain ⟨next,which,advanced,positive,flags⟩ := site.saved installed
  cases which
  obtain ⟨file,total,length,slices⟩ := advanced.scalar
  have ranges := slicesRange slices access.inUserRange
  obtain ⟨before,live,kind⟩ := connected.file
  change start.kernel.openFiles.openFiles.get? d.entry.openFileId = some before at live
  rw [same] at live
  cases Option.some.inj (d.openFilePresent.symm.trans live)
  cases socket.symm.trans kind
  have eq := CopyGrowth.kernel_after_growth site.growth
  have sourceFile := (site.inputFile d tab).2
  have atSocket : s.external.sockets.socket? sid = some sock := by
    have hit : a.kernel.socket? sid = some sock := same ▸ connected.socket
    simpa only [KernelData.socket?,congrArg KernelData.sockets eq] using hit
  have below := bounded sid sock atSocket
  have ws : s.external.sockets.waitSocket? s.external.openFiles it.file = some sock := by
    rw [file]
    simp only [Std.TreeMap.get?_eq_getElem?] at sourceFile
    unfold SocketTable.waitSocket?
    simp [sourceFile,access.writable.1,socket,below,atSocket,guard]
  have valid : s.external.sockets.socketWaitValid s.external.openFiles s.external.nextPidIdentity (.vsock (.send it)) = true := by
    simp only [SocketTable.socketWaitValid,SocketTransfer.valid,← length,beq_self_eq_true,ranges,
      positive,flags,ws,LinuxUser.Socket.vsockState?]
    simp [connected.connection]
    try decide
  obtain ⟨f,hit,_,kept⟩ := site.descriptions.kept _ _ sourceFile
  refine ⟨?_,sockets.waits _ valid,?_⟩
  · intro id mem
    have only : id ∈ [it.file] := mem
    obtain rfl := List.mem_singleton.mp only
    rw [file]
    exact ⟨f,hit,fun p bad => by
      have before := (privconst% ProvableZdr.Gate.Proof.Machine.Extra.IoReply ProvableZdr.Gate.Proof.Extra.KernelStop.kept_pipe) kept bad
      rw [socket] at before
      cases before⟩
  · intro scope
    have pages := writerSpaceAfter site (spaces scope)
    refine ⟨⟨total ▸ Nat.min_le_right ..,fun _ _ _ _ _ => pages.range ..⟩,?_,fun _ => site.number⟩
    intro child
    exact (target child (scope.resolve_left child) _ (fd ▸ (site.inputFile d tab).1) _ socket).elim

end ProvableZdr.Gate.Proof.Extra.KernelStop.IoFormation
