import ProvableZdr.Gate.Proof.Machine.Extra.ConnectReply

/-! `ConnectBlockedOperands`: PID 1's blocking connect leaves its caller waiting on the connect of
the call's own description, whose socket is `.connecting`. -/

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.ConnectOps
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls

/-- A blocked run from a kernel with `P` ends in a kernel with `Q`. -/
def BlockedFrom (P Q : KernelData → Prop) (op : SysM Outcome) : Prop :=
  ∀ (c last : Context), P c.kernel → op.run c = .ok (.blocked, last) → Q last.kernel

theorem BlockedFrom.read {α} {P Q : KernelData → Prop} {act : SysM α} {tail : α → SysM Outcome}
    (reads : Walk.Reads act) (rest : ∀ x, BlockedFrom P Q (tail x)) : BlockedFrom P Q (act >>= tail) := by
  intro c last pre ran
  obtain ⟨x, mid, first, second⟩ := run_bind_ok ran
  exact rest x _ _ (by rw [reads first]; exact pre) second

theorem BlockedFrom.step {α} {P P' Q : KernelData → Prop} {act : SysM α} {tail : α → SysM Outcome}
    (frame : ∀ {c mid : Context} {x}, P c.kernel → act.run c = .ok (x, mid) → P' mid.kernel)
    (rest : ∀ x, BlockedFrom P' Q (tail x)) : BlockedFrom P Q (act >>= tail) := by
  intro c last pre ran
  obtain ⟨x, mid, first, second⟩ := run_bind_ok ran
  exact rest x _ _ (frame pre first) second

theorem BlockedFrom.returns {P Q : KernelData → Prop} (v : BitVec 64) :
    BlockedFrom P Q (pure (.returns v)) := by
  rintro _ _ _ ⟨⟩

theorem BlockedFrom.throws {α} {P Q : KernelData → Prop} (e : Stop) (tail : α → SysM Outcome) :
    BlockedFrom P Q (throw e >>= tail) := by
  intro c last _ ran
  obtain ⟨_, _, bad, _⟩ := run_bind_ok ran
  cases bad

theorem BlockedFrom.tail {P Q : KernelData → Prop} {op : SysM Outcome} (one : BlockedFrom P Q op) :
    BlockedFrom P Q (op >>= fun v => pure v) := by
  intro c last pre ran
  obtain ⟨_, _, left, right⟩ := run_bind_ok ran
  cases right
  exact one _ _ pre left

theorem BlockedFrom.block {P Q : KernelData → Prop} (w : Wait)
    (fits : ∀ k tid t e, P k → k.current = some tid → k.task? tid = some t → t.phase = .syscall e →
      Q (k.setTask tid {t with phase := .blocked e w})) : BlockedFrom P Q (Syscalls.block w) := by
  intro c last pre ran
  obtain ⟨_, tid, t, e, current, found, phase, eq⟩ := Contracts.Attempt.block_run_frame ran
  rw [eq]
  exact fits _ tid t e pre current found phase

/-- Socket `id` has vsock state `st`; the descriptions, the socket count and the selection are
the base's. -/
def At (base : KernelData) (id : SocketId) (st : LinuxUser.Socket.VsockState) (k : KernelData) : Prop :=
  k.openFiles = base.openFiles ∧ k.sockets.nextSocket = base.sockets.nextSocket ∧ k.current = base.current ∧
    ∃ sock, k.socket? id = some sock ∧ sock.protocolState = .vsock st

/-- The caller waits on the connect of `file`, and socket `id` is connecting. -/
def Left (base : KernelData) (file : OpenFileId) (id : SocketId) (k : KernelData) : Prop :=
  k.openFiles = base.openFiles ∧ k.sockets.nextSocket = base.sockets.nextSocket ∧ k.current = base.current ∧
    (∃ sock peer, k.socket? id = some sock ∧ sock.protocolState = .vsock (.connecting peer)) ∧
    ∀ tid t e w, k.current = some tid → k.task? tid = some t → t.phase = .blocked e w →
      w = .socket (.vsock (.connect file))

private abbrev setVsock := (privconst% LinuxUser.Syscalls.Socket.Vsock LinuxUser.Syscalls.Socket.Vsock.setState)

theorem set_frame {base id st st'} {c mid : Context} {x : Unit} (pre : At base id st c.kernel)
    (ran : (setVsock id st').run c = .ok (x, mid)) : At base id st' mid.kernel := by
  cases ran
  obtain ⟨files, next, current, sock, row, _⟩ := pre
  refine ⟨files, next, current, {sock with protocolState := .vsock st'}, ?_, rfl⟩
  have inTable : c.kernel.sockets.socket? id = some sock := row
  change (c.kernel.sockets.modify id _).socket? id = _
  simp only [SocketTable.socket?, SocketTable.modify, Std.TreeMap.get?_eq_getElem?] at inTable ⊢
  simp [inTable]

theorem emit_reads (id : SocketId) (out : Socket.NetworkOutput) : Walk.Reads (Socket.Network.emit id out) := by
  intro c last v ran
  cases ran
  rfl

theorem orGap_reads (errors uncovered : List Errno) (gap : String) :
    Walk.Reads (readErrorAnswerOrGap? errors uncovered gap) := by
  unfold readErrorAnswerOrGap? noAnswerLeft
  repeat' reads_step

theorem left_of_at {base : KernelData} {file : OpenFileId} {id : SocketId} {peer} {k : KernelData}
    {tid : Tid} {t : Task} {e : SyscallEntry} (pre : At base id (.connecting peer) k)
    (current : k.current = some tid) :
    Left base file id (k.setTask tid {t with phase := .blocked e (.socket (.vsock (.connect file)))}) := by
  obtain ⟨files, next, cur, sock, row, protocol⟩ := pre
  refine ⟨files, next, cur, ⟨sock, peer, row, protocol⟩, ?_⟩
  intro tid' t' e' w' cur' found' phase'
  have same : tid' = tid := Option.some.inj (cur'.symm.trans current)
  subst same
  simp only [task?_setTask, ite_true, Option.some.injEq] at found'
  subst found'
  cases phase'
  rfl

set_option maxHeartbeats 2000000 in
theorem vsock_connect {base file id sock state bytes nb} :
    BlockedFrom (At base id state) (Left base file id) (Socket.Vsock.connect file id sock state bytes nb) := by
  unfold Socket.Vsock.connect
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Socket.Vsock `LinuxUser.Syscalls.Socket.Vsock.awaitConnection))))
  cases state <;>
  repeat' (try dsimp only) <;> (try simp only [Bool.false_eq_true, ite_false, ite_true, pure_bind]) <;> first
    | with_reducible exact BlockedFrom.returns _
    | with_reducible apply BlockedFrom.throws
    | with_reducible exact BlockedFrom.tail (BlockedFrom.block _ fun _ _ _ _ pre current _ _ => left_of_at pre current)
    | with_reducible exact BlockedFrom.block _ fun _ _ _ _ pre current _ _ => left_of_at pre current
    | with_reducible refine BlockedFrom.step (fun pre ran => set_frame pre ran) (fun _ => ?_)
    | with_reducible refine BlockedFrom.read (emit_reads _ _) (fun _ => ?_)
    | with_reducible refine BlockedFrom.read (orGap_reads _ _ _) (fun _ => ?_)
    | with_reducible refine BlockedFrom.read Walk.Reads.getState (fun _ => ?_)
    | with_reducible refine BlockedFrom.read Walk.Reads.task (fun _ => ?_)
    | with_reducible refine BlockedFrom.read (Walk.Reads.errors _) (fun _ => ?_)
    | split

theorem BlockedFrom.mono {P P' Q Q' : KernelData → Prop} {op : SysM Outcome} (h : BlockedFrom P Q op)
    (pre : ∀ k, P' k → P k) (post : ∀ k, Q k → Q' k) : BlockedFrom P' Q' op :=
  fun c last p ran => post _ (h c last (pre _ p) ran)

/-- A description lookup reads the kernel; a found description is in the table, not `O_PATH`. -/
theorem description_run {c mid : Context} {fd : BitVec 32} {v}
    (ran : (LinuxUser.Syscalls.Files.openDescription? fd).run c = .ok (v, mid)) :
    mid.kernel = c.kernel ∧ ∀ file opened, v = some (file, opened) →
      c.kernel.openFiles.openFiles.get? file = some opened ∧
        opened.hasFlag LinuxUser.Syscalls.Files.OpenFlags.O_PATH = false := by
  unfold LinuxUser.Syscalls.Files.openDescription? at ran
  obtain ⟨st, m1, r1, ran⟩ := run_bind_ok ran
  cases r1
  obtain ⟨tab, m2, r2, ran⟩ := run_bind_ok ran
  have e2 := Walk.Reads.table r2
  obtain ⟨cx, m3, r3, ran⟩ := run_bind_ok ran
  have e3 := Walk.Reads.descriptor _ _ _ r3
  split at ran
  · rename_i context
    split at ran
    · cases ran
      exact ⟨e3.trans e2, fun _ _ eq => by cases eq⟩
    · rename_i notPath
      cases ran
      refine ⟨e3.trans e2, fun file opened eq => ?_⟩
      cases eq
      exact ⟨context.openFilePresent, by simpa using notPath⟩
  · cases ran
    exact ⟨e3.trans e2, fun _ _ eq => by cases eq⟩

/-- A socket lookup reads the kernel; a found socket is the description's target. -/
theorem socket_run {c mid : Context} {opened : OpenFile} {v}
    (ran : (Socket.socketFromFile opened).run c = .ok (v, mid)) :
    mid.kernel = c.kernel ∧ ∀ id client, v = .ok (id, client) →
      opened.target = .socket id ∧ c.kernel.socket? id = some client := by
  unfold Socket.socketFromFile at ran
  split at ran
  · rename_i id test
    have target : opened.target = .socket id := by
      revert test
      cases opened.target <;> simp [OpenTarget.testSocket]
    simp only [StateT.run_bind, StateT.run_get, pure_bind] at ran
    split at ran
    · rename_i sock found
      cases ran
      exact ⟨rfl, fun _ _ eq => by cases eq; exact ⟨target, found⟩⟩
    · cases ran
  · cases ran
  · cases ran
    exact ⟨rfl, fun _ _ eq => by cases eq⟩

theorem BlockedFrom.description {base : KernelData} {Q : KernelData → Prop} {fd : BitVec 32}
    {tail : Option (OpenFileId × OpenFile) → SysM Outcome}
    (found : ∀ file opened, base.openFiles.openFiles.get? file = some opened →
      opened.hasFlag LinuxUser.Syscalls.Files.OpenFlags.O_PATH = false →
      BlockedFrom (· = base) Q (tail (some (file, opened))))
    (missing : BlockedFrom (· = base) Q (tail none)) :
    BlockedFrom (· = base) Q (LinuxUser.Syscalls.Files.openDescription? fd >>= tail) := by
  intro c last pre ran
  obtain ⟨v, mid, first, second⟩ := run_bind_ok ran
  obtain ⟨same, facts⟩ := description_run first
  have pre' : mid.kernel = base := same.trans pre
  cases v with
  | none => exact missing _ _ pre' second
  | some pair =>
    obtain ⟨file, opened⟩ := pair
    obtain ⟨row, path⟩ := facts file opened rfl
    rw [pre] at row
    exact found file opened row path _ _ pre' second

theorem BlockedFrom.socket {base : KernelData} {Q : KernelData → Prop} (vsock : OnlyVsockSockets base)
    {opened : OpenFile} {tail : Except Errno (SocketId × LinuxUser.Socket) → SysM Outcome}
    (found : ∀ id client st, opened.target = .socket id → base.socket? id = some client →
      client.protocolState = .vsock st → BlockedFrom (· = base) Q (tail (.ok (id, client))))
    (bad : ∀ e, BlockedFrom (· = base) Q (tail (.error e))) :
    BlockedFrom (· = base) Q (Socket.socketFromFile opened >>= tail) := by
  intro c last pre ran
  obtain ⟨v, mid, first, second⟩ := run_bind_ok ran
  obtain ⟨same, facts⟩ := socket_run first
  have pre' : mid.kernel = base := same.trans pre
  cases v with
  | error e => exact bad e _ _ pre' second
  | ok pair =>
    obtain ⟨id, client⟩ := pair
    obtain ⟨target, row⟩ := facts id client rfl
    rw [pre] at row
    obtain ⟨st, kind⟩ := vsock id client row
    exact found id client st target row kind _ _ pre' second

theorem optional_reads (c : Prop) [Decidable c] (addr : BitVec 64) (n : Nat) :
    Walk.Reads (if c then pure (some []) else readUserBytes addr n) := by
  split
  · exact Walk.Reads.ret _
  · exact Walk.Reads.readBytes _ _

/-- What a blocked connect call leaves: its caller waits on the connect of the argument's
description, whose socket is connecting. -/
def Done (base : KernelData) (k : KernelData) : Prop :=
  ∃ file opened id, base.openFiles.openFiles.get? file = some opened ∧
    opened.hasFlag LinuxUser.Syscalls.Files.OpenFlags.O_PATH = false ∧ opened.target = .socket id ∧
    (base.socket? id).isSome ∧ Left base file id k

set_option maxHeartbeats 2000000 in
theorem execute_blocked {base : KernelData} (vsock : OnlyVsockSockets base) (args : Socket.Connect.Arguments) :
    BlockedFrom (· = base) (Done base) (Socket.Connect.execute args) := by
  unfold Socket.Connect.execute
  refine BlockedFrom.description (fun file opened fileRow path => ?_) ?_
  · repeat' (try dsimp only) <;> (try simp only [pure_bind, Bool.false_eq_true, ite_false, ite_true]) <;> first
      | with_reducible exact BlockedFrom.returns _
      | with_reducible apply BlockedFrom.throws
      | (rw [‹LinuxUser.Socket.protocolState _ = .vsock _›])
      | with_reducible refine BlockedFrom.socket vsock (fun id client st target sockRow kind => ?_) (fun _ => ?_)
      | with_reducible refine BlockedFrom.read (Walk.Reads.errors _) (fun _ => ?_)
      | with_reducible refine BlockedFrom.read (optional_reads _ _ _) (fun _ => ?_)
      | with_reducible refine BlockedFrom.read (Walk.Reads.readBytes _ _) (fun _ => ?_)
      | split
    all_goals first
      | exact BlockedFrom.tail (BlockedFrom.mono vsock_connect
          (fun k eq => by subst eq; exact ⟨rfl, rfl, rfl, client, sockRow, by first | exact kind | rfl⟩)
          (fun k left => ⟨file, opened, id, fileRow, path, target, by rw [sockRow]; rfl, left⟩))
      | exact BlockedFrom.mono vsock_connect
          (fun k eq => by subst eq; exact ⟨rfl, rfl, rfl, client, sockRow, by first | exact kind | rfl⟩)
          (fun k left => ⟨file, opened, id, fileRow, path, target, by rw [sockRow]; rfl, left⟩)
  · dsimp only
    exact BlockedFrom.returns _

/-- `ConnectBlockedOperands`, proved: through stack growth the blocked call ran the connect body,
which left PID 1 waiting on its description's connect with the socket connecting. -/
theorem blockedOperands : ConnectBlockedOperands := by
  intro h s w answers r call inv mi stop pending number ran out t wait row phase
  obtain ⟨start, last, ⟨tables, vs, socks⟩, body, result⟩ := blocked_catalog_body_at
    (op := fun raw => Socket.Connect.execute (Socket.Connect.Arguments.decode raw))
    (fun u => OnlyVsockSockets u ∧ u.sockets = s.external.sockets) ⟨mi.sockets, rfl⟩
    (fun u id st n pm kind old => by unfold StackGrowth.grow; split <;> exact old) rfl ran out
  obtain ⟨file, opened, id, fileRow, path, target, present, files, next, current,
    ⟨sock, peer, sockRow, protocol⟩, waits⟩ := execute_blocked vs _ _ _ rfl body
  rw [result] at row ⊢
  have cur : last.kernel.current = some pid1 := current.trans (tables.current.trans call.selected)
  have shape := waits pid1 t call.entry wait cur row phase
  subst shape
  have fileLast : last.kernel.openFiles.openFiles.get? file = some opened := by rw [files]; exact fileRow
  have below : id < last.kernel.sockets.nextSocket := by
    rw [next, socks]
    obtain ⟨client, atStart⟩ := Option.isSome_iff_exists.mp present
    have atS : s.external.socket? id = some client := by
      have e : start.kernel.sockets.socket? id = some client := atStart
      rw [socks] at e
      exact e
    exact stop.ownership.2 id client atS
  have inTable : last.kernel.sockets.socket? id = some sock := sockRow
  have ws : last.kernel.sockets.waitSocket? last.kernel.openFiles file = some sock := by
    have fl : last.kernel.openFiles.openFiles[file]? = some opened := by
      rw [← Std.TreeMap.get?_eq_getElem?]; exact fileLast
    unfold SocketTable.waitSocket?
    simp [fl, path, target, below, inTable, guard]
  refine ⟨?_, ?_, ?_, file, rfl⟩
  · intro f mem
    simp only [Wait.references, SocketWait.references, List.mem_singleton] at mem
    subst mem
    exact ⟨opened, fileLast, fun p eq => by rw [target] at eq; cases eq⟩
  · intro sw eq
    cases eq
    simp [SocketTable.socketWaitValid, ws, LinuxUser.Socket.vsockState?, protocol]
  · trivial

end ProvableZdr.Gate.Proof.Extra.KernelStop.ConnectOps
