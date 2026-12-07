import ProvableZdr.Gate.Proof.Sub.Port.BootLedger.HeartbeatReplies.WriteKernel
import ProvableZdr.Gate.Proof.Sub.Port.BootLedger.HeartbeatReplies.Gather
import ProvableZdr.Gate.Proof.Sub.Port.BootLedger.SocketConnect.SocketReply
import ProvableZdr.Gate.Proof.Sub.Port.BootLedger.Defs

/-! # Boot ledger: the reply to PID 1's pending heartbeat `write`

`write_reply`: the reply either returns `v ≠ 1` emitting nothing, blocks PID 1 emitting nothing,
or emits `0xb7` on the heartbeat socket (connected to CID 3, port 9000) and returns 1. PID 1's
descriptors, the socket peers, the NSM log and every other task are kept. -/

namespace ProvableZdr.Gate.Proof.Boot.K2d
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls

/-- What a PID-1 call that only touches the socket table (and PID 1's own phase) keeps. -/
structure Kept (s u : KernelState) : Prop where
  others : ∀ t, t ≠ pid1 → u.external.task? t = s.external.task? t
  nsm : u.external.drivers.nsmRequests = s.external.drivers.nsmRequests
  fds : ∀ n, descriptorFile? u pid1 n = descriptorFile? s pid1 n
  peers : SamePeers s.external.sockets u.external.sockets

/-- The three ways the reply to PID 1's heartbeat write ends. -/
inductive WriteReplied (s u : KernelState) (es : List Event) (entry : SyscallEntry) (task : Task)
    (fd id : Nat) : Prop where
  | returned (v : BitVec 64) (ne : v ≠ 1) (events : es = [])
      (found : u.external.task? pid1 = some {task with phase := .user})
      (current : u.external.current = some pid1)
      (context : Machine.ThreadContext.capture u = entry.complete v) (kept : Kept s u)
  | blocked (t' : Task) (w : Wait) (events : es = []) (found : u.external.task? pid1 = some t')
      (phase : t'.phase = .blocked entry w) (kept : Kept s u)
  | sent (events : es = [.socketOutput id (.stream [0xb7])])
      (found : u.external.task? pid1 = some {task with phase := .user})
      (current : u.external.current = some pid1)
      (context : Machine.ThreadContext.capture u = entry.complete 1) (kept : Kept s u)
      (f : OpenFile) (file : descriptorFile? s pid1 fd = some f)
      (peer : installed.vsock.peer s f = some (3, 9000))

theorem descriptorFile_parts {s : KernelState} {t : Task} {n : Nat} {f : OpenFile}
    (row : s.external.task? pid1 = some t) (hf : descriptorFile? s pid1 n = some f) :
    ∃ table desc, s.external.fileTable? t.fileTable = some table ∧ table.descriptors.get? n = some desc ∧
      s.external.openFiles.openFiles.get? desc.openFileId = some f := by
  unfold descriptorFile? at hf
  rw [row] at hf
  cases ht : s.external.fileTable? t.fileTable with
  | none => simp [ht] at hf
  | some table =>
    have hf' : (table.descriptors.get? n).bind
        (fun e => s.external.openFiles.openFiles.get? e.openFileId) = some f := by simpa [ht] using hf
    cases hd : table.descriptors.get? n with
    | none => rw [hd] at hf'; cases hf'
    | some desc => rw [hd] at hf'; exact ⟨table, desc, rfl, hd, hf'⟩

/-- A blocked outcome: the events are the handler's and the kernel is the handler's with no
selected task (PID 1's rseq refresh scheduled or not). -/
theorem blocked_complete {s u : KernelState} {r : Syscalls.Result} {es t}
    (outcome : r.outcome = .blocked) (done : Engine.completeSyscall P s t r = .next u es) :
    es = r.events ∧ (u.external = {r.kernel with current := none} ∨
      u.external = {Rseq.scheduleRefreshFor r.kernel t with current := none}) := by
  simp only [Engine.completeSyscall, Rseq.guardTransition, outcome] at done
  split at done <;> try contradiction
  split at done
  · cases done
    exact ⟨rfl, .inl rfl⟩
  · split at done <;> try contradiction
    split at done <;> try contradiction
    cases done
    exact ⟨rfl, .inr rfl⟩

/-- The returned outcome of a handler that changed only the socket table. -/
theorem returned_facts {s u : KernelState} {es} {r : Syscalls.Result} (mi : MachineInv s)
    (call : KernelData.PendingSyscall s.external pid1) (cur : s.external.current = some pid1)
    {S : LinuxUser.SocketTable} {v : BitVec 64} (same : SamePeers s.external.sockets S)
    (out : r.outcome = .returns v) (kern : r.kernel = {s.external with sockets := S})
    (done : Engine.completeSyscall P s pid1 r = .next u es) :
    es = r.events ∧ u.external.task? pid1 = some {call.task with phase := .user} ∧
      u.external.current = some pid1 ∧
      Machine.ThreadContext.capture u = call.entry.complete v ∧ Kept s u := by
  obtain ⟨_, row, phase⟩ := pendingSyscall_lookup call
  have rowR : r.kernel.task? pid1 = some call.task := by rw [kern]; exact row
  obtain ⟨parent, saved, rfl, events⟩ := K2c.quiet_return out
    (fun t got => mi.pid1.pid1Quiet.not_pending (by rw [kern] at got; exact got))
    (fun t got => (mi.pid1.settled t (by rw [kern] at got; exact got)).notify)
    done
  obtain ⟨_, prow, pphase⟩ := pendingSyscall_lookup parent
  have ptask : parent.task = call.task := Option.some.inj (prow.symm.trans rowR)
  have pentry : parent.entry = call.entry := by
    have e : Task.Phase.syscall parent.entry = .syscall call.entry :=
      pphase.symm.trans ((congrArg Task.phase ptask).trans phase)
    injection e
  refine ⟨events, ?_, ?_, ?_, ⟨?_, ?_, ?_, ?_⟩⟩
  · simp [Engine.resumeSyscall, task?_setTask, ptask]
  · show r.kernel.current = _
    rw [kern]; exact cur
  · rw [pentry]; exact K2c.capture_installUser (call.entry.complete v) {s with external := r.kernel}
  · intro t ne
    simp [Engine.resumeSyscall, task?_setTask, Ne.symm ne, kern]
    rfl
  · show r.kernel.drivers.nsmRequests = _
    rw [kern]
  · intro n
    unfold descriptorFile?
    simp [Engine.resumeSyscall, task?_setTask, rowR, ptask, row, kern]
    rfl
  · show SamePeers _ r.kernel.sockets
    rw [kern]; exact same

theorem write_reply {h s u es answers} (mi : MachineInv s) (layout : Control.ImageLayout h s)
    (call : KernelData.PendingSyscall s.external pid1) (cur : s.external.current = some pid1)
    (pend : s.external.pendingSyscall? pid1 = some call)
    (nr : Engine.syscallNumber call.entry.context = 1) {fd id : Nat}
    (fdArg : ((Engine.syscallArguments call.entry.context).arg1.setWidth 32).toNat = fd)
    (bufArg : (Engine.syscallArguments call.entry.context).arg2 = 0x40714e)
    (lenArg : (Engine.syscallArguments call.entry.context).arg3 = 1)
    (sockFd : SockFd s fd id) (peerFd : PeerFd s fd)
    (step : Engine.step P s (.reply answers) = .next u es) :
    WriteReplied s u es call.entry call.task fd id := by
  obtain ⟨_, row, phase⟩ := pendingSyscall_lookup call
  obtain ⟨r, ran, done⟩ := K2c.reply_run mi call cur pend step
  rw [nr] at ran
  obtain ⟨f, hf, tgt⟩ : ∃ f, descriptorFile? s pid1 fd = some f ∧ f.target = .socket id := by
    unfold SockFd at sockFd
    cases hd : descriptorFile? s pid1 fd with
    | none => simp [hd] at sockFd
    | some f =>
      refine ⟨f, rfl, ?_⟩
      rw [hd, Option.bind_some] at sockFd
      change (match f.target with | .socket sock => some sock | _ => none) = some id at sockFd
      split at sockFd
      · rename_i i hi
        cases sockFd
        exact hi
      · cases sockFd
  obtain ⟨table, desc, htab, hdesc, hopen⟩ := descriptorFile_parts row hf
  have tab : s.external.currentFileTable? = some table := by
    simp [KernelData.currentFileTable?, KernelData.currentTask?, cur, row, htab]
  obtain ⟨_, _, _, sp, _, sp0, _⟩ := layout.source
  have tsp := layout.taskSpace _ row
  have space : s.external.currentSpace? = some sp := by
    simp [KernelData.currentSpace?, KernelData.currentTask?, cur, row, tsp, sp0]
  have full := (heartbeat_buffer layout sp0).1
  have port : ∀ sock peer q, s.external.socket? id = some sock →
      sock.protocolState = .vsock (.connected peer q) → peer.port = 9000 := by
    intro sock peer q found protocol
    have p := peerFd.1 f hf (peer.cid.toNat, peer.port.toNat) (by
      rw [vsock_peer_eq]
      simp [tgt, KernelData.socketForTarget?, found, LinuxUser.Socket.vsockState?, protocol])
    have : peer.port.toNat = 9000 := (Prod.mk.inj p).2
    exact BitVec.eq_of_toNat_eq this
  have result := heartbeat_write cur row phase mi.pid1.pid1Process mi.pid1.pid1Quiet mi.defaultActions
    mi.pid1.noKvm mi.sockets tab (fdArg ▸ hdesc) hopen tgt space full
    (fun rest => heartbeat_gather layout sp0 rfl space rest (some []) (Engine.cpuInfo P))
    bufArg lenArg port ran
  cases result with
  | quiet S same v ne out kern ev =>
    obtain ⟨events, found, current, context, kept⟩ := returned_facts mi call cur same out kern done
    exact .returned v ne (events.trans ev) found current context kept
  | blocked w out kern ev =>
    obtain ⟨events, eq⟩ := blocked_complete out done
    have rowB : r.kernel.task? pid1 = some {call.task with phase := .blocked call.entry w} := by
      rw [kern, task?_setTask]; simp
    have keptOf (t' : Task) (found' : u.external.task? pid1 = some t')
        (fileTable : t'.fileTable = call.task.fileTable)
        (others : ∀ t, t ≠ pid1 → u.external.task? t = r.kernel.task? t)
        (rest : u.external.fileTables = r.kernel.fileTables ∧ u.external.openFiles = r.kernel.openFiles ∧
          u.external.drivers.nsmRequests = r.kernel.drivers.nsmRequests ∧ u.external.sockets = r.kernel.sockets) : Kept s u := by
      obtain ⟨ft, ofs, nsm, socks⟩ := rest
      refine ⟨fun t ne => ?_, ?_, fun n => ?_, ?_⟩
      · rw [others t ne, kern, task?_setTask, if_neg (Ne.symm ne)]
      · rw [nsm, kern]; rfl
      · unfold descriptorFile?
        rw [found', row]
        simp only [Option.bind_eq_bind, Option.bind_some, fileTable]
        rw [show u.external.fileTable? = s.external.fileTable? by
          funext x; simp [KernelData.fileTable?, ft, kern]; rfl]
        rw [show u.external.openFiles = s.external.openFiles by rw [ofs, kern]; rfl]
      · rw [socks, kern]; exact SamePeers.refl _
    rcases eq with eq | eq
    · refine .blocked {call.task with phase := .blocked call.entry w} w (events.trans ev)
        (by rw [eq]; exact rowB) rfl
        (keptOf {call.task with phase := .blocked call.entry w} (by rw [eq]; exact rowB) rfl
          (fun t _ => by rw [eq]; try rfl) ⟨by rw [eq]; try rfl, by rw [eq]; try rfl, by rw [eq]; try rfl, by rw [eq]; try rfl⟩)
    · have rowU : u.external.task? pid1 =
          some (Rseq.scheduleRefresh {call.task with phase := .blocked call.entry w}) := by
        rw [eq]
        change (Rseq.scheduleRefreshFor r.kernel pid1).task? pid1 = _
        rw [Rseq.scheduleRefreshFor, task?_modifyTask, if_pos rfl, rowB]; rfl
      refine .blocked _ w (events.trans ev) rowU rfl
        (keptOf _ rowU rfl (fun t ne => ?_) ⟨by rw [eq]; rfl, by rw [eq]; rfl, by rw [eq]; rfl, by rw [eq]; rfl⟩)
      rw [eq]
      change (Rseq.scheduleRefreshFor r.kernel pid1).task? t = _
      rw [Rseq.scheduleRefreshFor, task?_modifyTask, if_neg (Ne.symm ne)]
  | sent S same sock found peer q conn out kern ev =>
    obtain ⟨events, found', current, context, kept⟩ := returned_facts mi call cur same out kern done
    refine .sent (events.trans ev) found' current context kept f hf ?_
    have p := peerFd.1 f hf (peer.cid.toNat, peer.port.toNat) (by
      rw [vsock_peer_eq]
      simp [tgt, KernelData.socketForTarget?, found, LinuxUser.Socket.vsockState?, conn])
    rw [vsock_peer_eq]
    simp [tgt, KernelData.socketForTarget?, found, LinuxUser.Socket.vsockState?, conn]
    exact Prod.mk.inj p

end ProvableZdr.Gate.Proof.Boot.K2d
