import ProvableZdr.Gate.Contracts.Wire.WriteClosedPost
import ProvableZdr.Gate.Contracts.Wire.WriteCopyPacket
import ProvableZdr.Gate.Contracts.Wire.WriteAccess
import ProvableZdr.Gate.Contracts.Wire.ReadyCredit
import ProvableZdr.Gate.Proof.Sub.Port.BootLedger.SocketConnect.SocketKernel

/-! # Boot ledger: the kernel walk of PID 1's heartbeat `write`

`heartbeat_write`: PID 1's one-byte `write` of the heartbeat literal (buffer `0x40714e`) to a VSOCK
socket descriptor either returns a value other than 1 emitting nothing, blocks emitting nothing,
or emits the stream byte `0xb7` on its socket and returns 1. Only the socket table changes
(besides the blocked task), and every socket keeps its peer. -/

namespace ProvableZdr.Gate.Proof.Boot.K2d
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open LinuxUser.Syscalls.Files LinuxUser.Syscalls.Socket LinuxUser.Syscalls.Socket.Message
open ProvableZdr.Gate.Contracts.Wire

/-- The peer a socket names: connected or connecting, with its address. -/
def peerOf (sock : LinuxUser.Socket) : Option (Bool × LinuxUser.Socket.VsockAddress) :=
  match sock.vsockState? with
  | some (.connected p _) => some (true, p)
  | some (.connecting p) => some (false, p)
  | _ => none

/-- Two socket tables with the same sockets naming the same peers. -/
def SamePeers (a b : LinuxUser.SocketTable) : Prop :=
  ∀ i, (b.socket? i).map peerOf = (a.socket? i).map peerOf

theorem SamePeers.refl (a : LinuxUser.SocketTable) : SamePeers a a := fun _ => rfl

theorem socket?_modify (t : LinuxUser.SocketTable) (id other : SocketId)
    (f : LinuxUser.Socket → LinuxUser.Socket) :
    (t.modify id f).socket? other = if id = other then (t.socket? other).map f else t.socket? other := by
  by_cases same : id = other
  · subst other
    simp [LinuxUser.SocketTable.modify, LinuxUser.SocketTable.socket?]
  · have diff : compare id other ≠ .eq := by simpa using same
    simp [LinuxUser.SocketTable.modify, LinuxUser.SocketTable.socket?,
      Std.TreeMap.getElem?_modify, same, diff]

theorem SamePeers.modify {t : LinuxUser.SocketTable} {id : SocketId} {f : LinuxUser.Socket → LinuxUser.Socket}
    (keep : ∀ s, t.socket? id = some s → peerOf (f s) = peerOf s) : SamePeers t (t.modify id f) := by
  intro i
  rw [socket?_modify]
  split
  · rename_i same
    subst i
    cases h : t.socket? id with
    | none => rfl
    | some s => simp [keep s h]
  · rfl

/-- What PID 1's heartbeat write leaves. -/
inductive WriteResult (k : KernelData) (task : Task) (entry : SyscallEntry) (id : SocketId)
    (r : Syscalls.Result) : Prop where
  | quiet (S : LinuxUser.SocketTable) (same : SamePeers k.sockets S) (v : BitVec 64) (ne : v ≠ 1)
      (out : r.outcome = .returns v) (kern : r.kernel = {k with sockets := S}) (ev : r.events = [])
  | blocked (w : Wait) (out : r.outcome = .blocked)
      (kern : r.kernel = k.setTask pid1 {task with phase := .blocked entry w}) (ev : r.events = [])
  | sent (S : LinuxUser.SocketTable) (same : SamePeers k.sockets S) (sock : LinuxUser.Socket)
      (found : k.socket? id = some sock) (peer : LinuxUser.Socket.VsockAddress)
      (q : LinuxUser.Socket.VsockStream) (conn : sock.protocolState = .vsock (.connected peer q))
      (out : r.outcome = .returns 1) (kern : r.kernel = {k with sockets := S})
      (ev : r.events = [.socketOutput id (.stream [0xb7])])

theorem errno_ne_one (e : Errno) : e.result ≠ 1 := by
  intro h
  apply K2c.errno_big e
  rw [h]; decide

/-- The catalog runs a write handler whose body produced `(out, last)` to exactly that result. -/
theorem write_lift {k : KernelData} {args : RawArguments} {answers cpu r out} {last : Context}
    (body : (Write.execute (Write.Arguments.decode args)).run ⟨k,answers,[],some [],cpu⟩ = .ok (out,last))
    (release : ∀ v, out = .returns v → last.kernel.allKvmReferenced = true ∧ last.kernel.currentTask?.isSome = true)
    (run : Syscalls.execute k 1 args answers cpu = .ok r) :
    r = ⟨out, last.kernel, last.events⟩ := by
  let handler := Write.execute (Write.Arguments.decode args)
  let ctx : Context := ⟨k,answers,[],none,cpu⟩
  have grew := VM.growingStacks_run_ok handler ctx _ _ body
  have wrapped : (withDriverReleaseOnReturn (growingStacks handler)).run ctx =
      .ok (out,{last with failedGrowths := none}) := by
    cases out with
    | returns v =>
      obtain ⟨refs,task⟩ := release v rfl
      exact VM.withDriverReleaseOnReturn_run_returns _ _ _ _ grew refs task
    | _ =>
      simp only [withDriverReleaseOnReturn,StateT.run_bind,grew,ok_bind]
      rfl
  change runOutcome k answers (withDriverReleaseOnReturn (growingStacks handler)) cpu = .ok r at run
  unfold runOutcome at run
  change (StateT.run _ ctx >>= _) = _ at run
  rw [wrapped] at run
  cases h : last.answers with
  | nil =>
    have e : (Except.ok r : Except Stop Syscalls.Result) = .ok ⟨out, last.kernel, last.events⟩ := by
      rw [← run]; simp [h]; rfl
    exact Except.ok.inj e
  | cons _ _ =>
    simp [h] at run
    cases run

theorem vsockHeld_run {ctx : Context} {file : OpenFileId} {f : OpenFile} {id sock st}
    (opened : ctx.kernel.openFiles.openFiles.get? file = some f) (target : f.target = .socket id)
    (found : ctx.kernel.socket? id = some sock) (protocol : sock.protocolState = .vsock st) :
    (vsockHeld file).run ctx = .ok ((id, sock, st), ctx) := by
  simp only [vsockHeld, heldSocket, StateT.run_bind, StateT.run_get, pure_bind,
    opened, target, OpenTarget.testSocket, found, StateT.run_pure, protocol]
  rfl

/-- PID 1's heartbeat write (`write(fd, 0x40714e, 1)` on a VSOCK socket descriptor). -/
theorem heartbeat_write {k : KernelData} {args : RawArguments} {answers cpu r task entry table desc file id sp}
    (current : k.current = some pid1) (row : k.task? pid1 = some task) (phase : task.phase = .syscall entry)
    (facts : Pid1ProcessFacts k) (quiet : Cleanup.Pid1SignalsQuiet k) (actions : Proof.Files.defaultActions k)
    (noKvm : VM.NoKvm k) (vsock : OnlyVsockSockets k)
    (tab : k.currentFileTable? = some table)
    (lookup : table.descriptors.get? (args.arg1.setWidth 32).toNat = some desc)
    (opened : k.openFiles.openFiles.get? desc.openFileId = some file) (target : file.target = .socket id)
    (space : k.currentSpace? = some sp) (full : sp.accessiblePrefix k.backing .read 0x40714e 1 = 1)
    (gathered : ∀ rest, (gather [⟨0x40714e,1⟩] 1).run ⟨k,.ok :: rest,[],some [],cpu⟩ =
      .ok (some [0xb7],⟨k,rest,[],some [],cpu⟩))
    (buf : args.arg2 = 0x40714e) (len : args.arg3 = 1)
    (port : ∀ sock peer q, k.socket? id = some sock → sock.protocolState = .vsock (.connected peer q) →
      peer.port = 9000)
    (run : Syscalls.execute k 1 args answers cpu = .ok r) : WriteResult k task entry id r := by
  have selected : k.currentTask? = some task := by simp [KernelData.currentTask?, current, row]
  have present : k.currentTask?.isSome = true := by simp [selected]
  have quietT : task.signalPending = false := quiet.not_pending row
  have released : k.allKvmReferenced = true ∧ k.currentTask?.isSome = true := ⟨noKvm.allKvmReferenced, present⟩
  have range : AddressSpace.isUserRange args.arg2.toNat args.arg3.toNat = true := by
    rw [buf, len]; decide
  cases hw : file.writable? with
  | none =>
    obtain ⟨-, rfl⟩ := write_unwritable_run tab lookup opened hw space present noKvm run
    exact .quiet k.sockets (.refl _) _ (errno_ne_one _) rfl rfl rfl
  | some wr =>
  have writable : file.writable?.isSome = true := by simp [hw]
  cases found : k.socket? id with
  | none =>
    have held : (heldSocket desc.openFileId).run ⟨k,answers,[],some [],cpu⟩ =
        .error (.invariant "socket target is absent") := by
      simp only [heldSocket, StateT.run_bind, StateT.run_get, pure_bind, opened, target,
        OpenTarget.testSocket, found]
      rfl
    have body : (Write.execute (Write.Arguments.decode args)).run ⟨k,answers,[],some [],cpu⟩ =
        .error (.invariant "socket target is absent") := by
      rw [write_socket_run tab lookup opened target writable space range]
      unfold Socket.Transfer.send
      rw [StateT.run_bind]
      change (heldSocket desc.openFileId).run _ >>= _ = _
      rw [held]
      rfl
    have grew := VM.growingStacks_run_error _ ⟨k,answers,[],none,cpu⟩ _ body (fun _ _ _ _ h => nomatch h)
    have stop := VM.runOutcome_release_error k answers _ _ grew
    change runOutcome k answers _ cpu = _ at run
    rw [stop] at run
    cases run
  | some sock =>
  obtain ⟨st, protocol⟩ := vsock id sock found
  let it := writeIterator args desc file
  let ctx : Context := ⟨k,answers,[],some [],cpu⟩
  have raw := scalar_vsock_run (answers := answers) (cpu := cpu) tab lookup opened target writable found protocol space range
  have itBuf : it.buffers = [⟨0x40714e,1⟩] := by
    simp [it, Stream.scalar, buf, len, maxRwCount]
  have itSize : it.remaining = 1 := by
    simp [it, Stream.scalar, len, maxRwCount]
  have itStart : it.completed = 0 := rfl
  have refuse {err : ReplyError} (kind : err = .missing ∨ err = .invalid)
      (bad : (Socket.Vsock.send it).run ctx = .error (.input err)) : False := by
    have stop := write_input_refused kind (raw.trans bad)
    rw [stop] at run
    cases run
  have finish {out : Outcome} {last : Context}
      (sent : (Socket.Vsock.send it).run ctx = .ok (out, last))
      (rel : ∀ v, out = .returns v → last.kernel.allKvmReferenced = true ∧ last.kernel.currentTask?.isSome = true) :
      r = ⟨out, last.kernel, last.events⟩ := write_lift (raw.trans sent) rel run
  have held : (vsockHeld it.file).run ctx = .ok ((id, sock, st), ctx) :=
    vsockHeld_run (f := file) opened target found protocol
  cases st with
  | connected peer q =>
    have conn : Connected ctx it id sock peer q := ⟨⟨file,opened,target⟩,found,protocol⟩
    have portNe : peer.port ≠ 4294967295#32 := by rw [port sock peer q found protocol]; decide
    by_cases closed : (sock.shutdown.write || q.peerReadShut) = true
    · have broken := pid1_broken_pipe (ctx := ctx) it.flags current facts quiet actions
      have sent : (Socket.Vsock.send it).run ctx = .ok (.returns Errno.EPIPE.result, ctx) := by
        unfold Socket.Vsock.send
        change (vsockHeld it.file >>= _).run ctx = _
        rw [StateT.run_bind, held, ok_bind]
        simp only [closed, itStart, ite_true]
        exact broken
      rw [finish sent (fun _ _ => released)]
      exact .quiet k.sockets (.refl _) _ (errno_ne_one _) rfl rfl rfl
    have openWrite : sock.shutdown.write = false := by
      cases h : sock.shutdown.write <;> simp_all
    have openPeer : q.peerReadShut = false := by
      cases h : q.peerReadShut <;> simp_all
    by_cases zero : q.sendSpace = 0
    · have wait := send_no_credit_on_stream conn openWrite openPeer portNe (by rw [itSize]; decide) zero
      by_cases blocking : it.flags &&& MSG_DONTWAIT = 0
      · have park := block_on_credit (ctx := ctx) it current selected phase quietT blocking
        rw [finish (wait.trans park) (fun _ h => nomatch h)]
        exact .blocked _ rfl rfl rfl
      · have returned : (waitForCredit it).run ctx = .ok (.returns
            (if it.completed == 0 then Errno.EAGAIN.result else BitVec.ofNat 64 it.completed), ctx) := by
          simp only [waitForCredit, bne_iff_ne.mpr blocking, ite_true]
          rfl
        rw [finish (wait.trans returned) (fun _ _ => released)]
        refine .quiet k.sockets (.refl _) _ ?_ rfl rfl rfl
        rw [itStart]; exact errno_ne_one _
    have one : min it.remaining q.sendSpace = 1 := by rw [itSize]; omega
    have positive : 0 < min it.remaining q.sendSpace := by rw [one]; decide
    have room : it.remaining ≤ LinuxUser.Socket.vsockMaxPacket := by rw [itSize]; decide
    rcases error_answer_cases ctx [.ENOMEM] with
      ⟨after,granted,alloc⟩ | ⟨err,after,member,input,alloc⟩ | ⟨err,kind,invalid⟩
    · obtain copied | fault | invalid := mapped_gather_cases (k := k) (length := 1) after cpu space
        (by decide : 0 < 1) (Nat.le_refl 1) (by decide) full
      · obtain ⟨bytes, rest2, ans, -⟩ := copied
        subst ans
        have copy : (gather it.buffers (min it.remaining q.sendSpace)).run {ctx with answers := .ok :: rest2} =
            .ok (some [0xb7], ⟨k,rest2,[],some [],cpu⟩) := by
          rw [itBuf, one]; exact gathered rest2
        have emitted := send_packet_on_stream conn openWrite openPeer
          (by simpa using portNe) room positive alloc copy
        have done_ : (advance it (min it.remaining q.sendSpace)).remaining = 0 := by
          simp [advance, itSize, one]; omega
        have doneC : (advance it (min it.remaining q.sendSpace)).completed = 1 := by
          simp [advance, itStart, one]
        dsimp only at emitted
        rw [if_pos done_, doneC] at emitted
        rw [finish emitted (fun _ _ => ⟨VM.NoKvm.allKvmReferenced ⟨noKvm.files, noKvm.vms⟩, present⟩)]
        refine .sent _ (SamePeers.modify ?_) sock found peer q protocol rfl rfl rfl
        intro s' hs
        cases Option.some.inj (hs.symm.trans found)
        simp [peerOf, LinuxUser.Socket.vsockState?, protocol]
      · obtain ⟨rest2, -, failed⟩ := fault
        have failed' : (gather it.buffers (min it.remaining q.sendSpace)).run
            {ctx with answers := after} = .ok (none, ⟨k,rest2,[],some [],cpu⟩) := by
          rw [itBuf, one]; exact failed
        have returned := send_copy_error_on_stream conn openWrite openPeer
          portNe room positive alloc failed'
        rw [finish returned (fun _ _ => released)]
        refine .quiet k.sockets (.refl _) _ ?_ rfl rfl rfl
        rw [itStart]; exact errno_ne_one _
      · obtain ⟨err, kind, failed⟩ := invalid
        have failed' : (gather it.buffers (min it.remaining q.sendSpace)).run
            {ctx with answers := after} = .error (.input err) := by
          rw [itBuf, one]; exact failed
        exact (refuse kind (send_packet_input_stop_on_stream conn openWrite
          openPeer portNe room positive (.inr ⟨_, alloc, failed'⟩))).elim
    · have returned := send_allocation_error_on_stream conn openWrite openPeer
        portNe room positive alloc
      rw [finish returned (fun _ _ => released)]
      refine .quiet k.sockets (.refl _) _ ?_ rfl rfl rfl
      rw [itStart]; exact errno_ne_one _
    · exact (refuse kind (send_packet_input_stop_on_stream conn openWrite
        openPeer portNe room positive (.inl invalid))).elim
  | _ =>
    have sent : (Socket.Vsock.send it).run ctx = .ok (.returns Errno.ENOTCONN.result, ctx) := by
      unfold Socket.Vsock.send
      change (vsockHeld it.file >>= _).run ctx = _
      rw [StateT.run_bind, held, ok_bind]
      rfl
    rw [finish sent (fun _ _ => released)]
    exact .quiet k.sockets (.refl _) _ (errno_ne_one _) rfl rfl rfl

end ProvableZdr.Gate.Proof.Boot.K2d
