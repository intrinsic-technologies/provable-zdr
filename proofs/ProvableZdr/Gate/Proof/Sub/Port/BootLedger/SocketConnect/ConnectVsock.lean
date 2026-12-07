import ProvableZdr.Gate.Proof.Sub.Port.BootLedger.SocketConnect.SocketKernel
import ProvableZdr.Gate.Contracts.Wire.SendPacketLoop
import ProvableZdr.Gate.Proof.Files.OpenPacket

/-! # Boot ledger: the AF_VSOCK half of PID 1's `connect` (42)

`vsock_connect_end`: a run of `Vsock.connect` either returns an errno, having changed at most the
socket table and emitted at most the decoded connect, or blocks PID 1 on the connect wait, either
with nothing done or after setting the socket to `.connecting peer` and emitting that connect. -/

namespace ProvableZdr.Gate.Proof.Boot.K2c
set_option linter.unusedSimpArgs false
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls LinuxUser.Syscalls.Socket

theorem bind_ok' {α β : Type} {a : SysM α} {f : α → SysM β} {ctx last : Context} {v : β}
    (ran : (a >>= f).run ctx = .ok (v, last)) :
    ∃ x mid, a.run ctx = .ok (x, mid) ∧ (f x).run mid = .ok (v, last) := by
  rw [StateT.run_bind] at ran
  cases first : a.run ctx with
  | error stop => rw [first] at ran; cases ran
  | ok pair => rw [first] at ran; exact ⟨pair.1, pair.2, rfl, ran⟩

theorem connect_bind_error {α β : Type} {a : SysM α} {f : α → SysM β} {c : Context} {e : Stop}
    (ran : (a >>= f).run c = .error e) :
    a.run c = .error e ∨ ∃ x mid, a.run c = .ok (x, mid) ∧ (f x).run mid = .error e := by
  rw [StateT.run_bind] at ran
  cases first : a.run c with
  | error e' => rw [first] at ran; cases ran; exact .inl rfl
  | ok pair => rw [first] at ran; exact .inr ⟨pair.1, pair.2, rfl, ran⟩

/-- The connect wait of `file`. -/
abbrev connectWait (file : OpenFileId) : Wait := .socket (.vsock (.connect file))

/-- The socket table with socket `id` set to `.connecting peer`. -/
def connecting (S : SocketTable) (id : SocketId) (peer : LinuxUser.Socket.VsockAddress) : SocketTable :=
  S.modify id ({ · with protocolState := .vsock (.connecting peer) } : LinuxUser.Socket → LinuxUser.Socket)

/-- The kernel with socket table `S`. -/
abbrev _root_.LinuxUser.KernelData.withSockets (k : KernelData) (S : SocketTable) : KernelData :=
  {k with sockets := S}

/-- PID 1 blocked on the connect wait of `file`. -/
def parked (k : KernelData) (task : Task) (entry : SyscallEntry) (file : OpenFileId) : KernelData :=
  k.setTask pid1 {task with phase := .blocked entry (connectWait file)}

/-- How a run of `Vsock.connect` ends. -/
inductive ConnectEnd (ctx : Context) (id : SocketId) (file : OpenFileId) (task : Task)
    (entry : SyscallEntry) (bytes : List UInt8) : Outcome → Context → Prop
  | returns (e : Errno) (c : Context) (S : SocketTable) (sent : List Event)
      (kernel : c.kernel = ctx.kernel.withSockets S) (events : c.events = ctx.events ++ sent)
      (out : sent = [] ∨ ∃ peer, Vsock.decodeAddress bytes = some peer ∧
        sent = [.socketOutput id (.vsockConnect peer)]) :
      ConnectEnd ctx id file task entry bytes (.returns e.result) c
  | waits (c : Context) (kernel : c.kernel = parked ctx.kernel task entry file)
      (events : c.events = ctx.events) (connecting : ∃ sock peer, ctx.kernel.socket? id = some sock ∧
        sock.protocolState = .vsock (.connecting peer)) :
      ConnectEnd ctx id file task entry bytes .blocked c
  | sent (peer : LinuxUser.Socket.VsockAddress) (c : Context)
      (dec : Vsock.decodeAddress bytes = some peer)
      (kernel : c.kernel = parked (ctx.kernel.withSockets (connecting ctx.kernel.sockets id peer)) task entry file)
      (events : c.events = ctx.events ++ [.socketOutput id (.vsockConnect peer)]) :
      ConnectEnd ctx id file task entry bytes .blocked c

/-- Replace the kernel. -/
abbrev _root_.LinuxUser.Syscalls.Context.withKernel (ctx : Context) (k : KernelData) : Context :=
  { ctx with kernel := k }

/-- Replace a task's phase. -/
abbrev _root_.LinuxUser.Task.withPhase (t : Task) (p : Task.Phase) : Task := { t with phase := p }

/-- Set a socket's VSOCK state. -/
abbrev setProto (st : LinuxUser.Socket.VsockState) (s : LinuxUser.Socket) : LinuxUser.Socket :=
  { s with protocolState := .vsock st }

private abbrev setVsock := (privconst% LinuxUser.Syscalls.Socket.Vsock LinuxUser.Syscalls.Socket.Vsock.setState)

theorem setVsock_run (ctx : Context) (id : SocketId) (st : LinuxUser.Socket.VsockState) :
    (setVsock id st).run ctx = .ok ((), ctx.withKernel (ctx.kernel.withSockets
      (ctx.kernel.sockets.modify id (setProto st)))) := rfl

theorem emit_run (ctx : Context) (id : SocketId) (out : LinuxUser.Socket.NetworkOutput) :
    (Network.emit id out).run ctx = .ok ((), {ctx with events := ctx.events ++ [.socketOutput id out]}) := rfl

theorem currentTask_eq {ctx c : Context} {t task : Task} (h : getCurrentTask.run ctx = .ok (t, c))
    (got : ctx.kernel.currentTask? = some task) : t = task ∧ c = ctx := by
  simp [getCurrentTask, got, StateT.run_bind, StateT.run_get] at h
  cases h; exact ⟨rfl, rfl⟩

theorem block_run {ctx : Context} {task : Task} {entry : SyscallEntry} (w : Wait)
    (cur : ctx.kernel.current = some pid1) (row : ctx.kernel.task? pid1 = some task)
    (ph : task.phase = .syscall entry) :
    (block w).run ctx = .ok (.blocked, ctx.withKernel (ctx.kernel.setTask pid1
      (task.withPhase (.blocked entry w)))) := by
  simp [block, getSyscallEntry, getCurrentTask, modifyCurrentTask, getCurrent, modifyKernel, setKernel,
    KernelData.currentTask?, cur, row, ph, bind, StateT.bind, get, getThe, MonadStateOf.get,
    StateT.get, pure, StateT.pure, StateT.run, Except.bind, Except.pure, modify, modifyGet,
    MonadStateOf.modifyGet, StateT.modifyGet]

theorem block_eq {ctx c : Context} {o : Outcome} {task : Task} {entry : SyscallEntry} {w : Wait}
    (h : (block w).run ctx = .ok (o, c))
    (cur : ctx.kernel.current = some pid1) (row : ctx.kernel.task? pid1 = some task)
    (ph : task.phase = .syscall entry) :
    o = .blocked ∧ c = ctx.withKernel (ctx.kernel.setTask pid1 (task.withPhase (.blocked entry w))) := by
  rw [block_run w cur row ph] at h
  cases h; exact ⟨rfl, rfl⟩

/-- A return of an errno with nothing done. -/
theorem ConnectEnd.plain {ctx c : Context} {id file task entry bytes} (e : Errno)
    (kernel : c.kernel = ctx.kernel) (events : c.events = ctx.events) :
    ConnectEnd ctx id file task entry bytes (.returns e.result) c :=
  .returns e c ctx.kernel.sockets [] (by rw [kernel]; try rfl) (by rw [events, List.append_nil]) (.inl rfl)

theorem errAns_ctx {L : List Errno} {ctx c1 : Context} {a}
    (h : (readErrorAnswer? L).run ctx = .ok (a, c1)) : c1 = { ctx with answers := c1.answers } := by
  rcases Contracts.Wire.error_answer_cases ctx L with ⟨rest, _, e⟩ | ⟨err, rest, _, _, e⟩ | ⟨err, _, e⟩ <;>
    rw [e] at h <;> cases h <;> rfl

private abbrev await := (privconst% LinuxUser.Syscalls.Socket.Vsock LinuxUser.Syscalls.Socket.Vsock.awaitConnection)

/-- `awaitConnection` with no signal pending blocks PID 1 on the connect wait. -/
theorem await_eq {ctx c : Context} {o : Outcome} {task : Task} {entry : SyscallEntry} {file : OpenFileId}
    (h : (await file).run ctx = .ok (o, c))
    (cur : ctx.kernel.current = some pid1) (row : ctx.kernel.task? pid1 = some task)
    (ph : task.phase = .syscall entry) (quiet : task.signalPending = false) :
    o = .blocked ∧ c = ctx.withKernel (ctx.kernel.setTask pid1
      (task.withPhase (.blocked entry (connectWait file)))) := by
  have curT : ctx.kernel.currentTask? = some task := by simp [KernelData.currentTask?, cur, row]
  first | unfold await at h | dsimp only [await] at h
  revert h
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Socket.Vsock `LinuxUser.Syscalls.Socket.Vsock.awaitConnection))))
  intro h
  obtain ⟨t, c5, h5, h⟩ := bind_ok' h
  obtain ⟨e1, e2⟩ := currentTask_eq h5 curT
  rw [e1, e2] at h
  rw [quiet] at h
  try dsimp only at h
  try simp only [Bool.false_eq_true, ite_false, pure_bind] at h
  first
    | exact block_eq h cur row ph
    | (obtain ⟨u, c6, h6, h⟩ := bind_ok' h
       cases h6
       exact block_eq h cur row ph)

/-- `awaitConnection` with no signal pending blocks PID 1 on the connect wait. -/
theorem await_run {ctx : Context} {task : Task} {entry : SyscallEntry} {file : OpenFileId}
    (cur : ctx.kernel.current = some pid1) (row : ctx.kernel.task? pid1 = some task)
    (ph : task.phase = .syscall entry) (quiet : task.signalPending = false) :
    (await file).run ctx = .ok (.blocked, ctx.withKernel (ctx.kernel.setTask pid1
      (task.withPhase (.blocked entry (connectWait file))))) := by
  have curT : ctx.kernel.currentTask? = some task := by simp [KernelData.currentTask?, cur, row]
  have gt : getCurrentTask.run ctx = .ok (task, ctx) := by
    simp only [getCurrentTask, StateT.run_bind, StateT.run_get, pure_bind, curT]; rfl
  cases h : (await file).run ctx with
  | ok p =>
    obtain ⟨o, c⟩ := p
    obtain ⟨rfl, rfl⟩ := await_eq h cur row ph quiet
    rfl
  | error e =>
    exfalso
    first | unfold await at h | dsimp only [await] at h
    revert h
    run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
      `LinuxUser.Syscalls.Socket.Vsock `LinuxUser.Syscalls.Socket.Vsock.awaitConnection))))
    intro h
    rcases connect_bind_error h with h | ⟨t, c5, h5, h⟩
    · rw [gt] at h; cases h
    rw [gt] at h5; cases h5
    rw [quiet] at h
    try dsimp only at h
    try simp only [Bool.false_eq_true, ite_false, pure_bind] at h
    first
      | (rw [block_run _ cur row ph] at h; cases h)
      | (rcases connect_bind_error h with h | ⟨_, _, h6, h⟩
         · cases h
         · cases h6; rw [block_run _ cur row ph] at h; cases h)

private theorem answer_ctx {c c' : Context} {a : Answer} (h : readAnswer.run c = .ok (a, c')) :
    c' = { c with answers := c'.answers } := by
  unfold readAnswer at h
  obtain ⟨g, c1, hg, h⟩ := bind_ok' h
  cases hg
  split at h
  · cases h
  · obtain ⟨u, c2, hs, h⟩ := bind_ok' h
    cases hs
    cases h
    rfl

/-- `readErrorAnswerOrGap?` reads answers and changes nothing else. -/
theorem errGap_ctx {E U : List Errno} {g : String} {ctx c1 : Context} {a}
    (h : (readErrorAnswerOrGap? E U g).run ctx = .ok (a, c1)) : c1 = { ctx with answers := c1.answers } := by
  unfold readErrorAnswerOrGap? at h
  obtain ⟨r, c0, h0, h⟩ := bind_ok' h
  have e0 := answer_ctx h0
  repeat' first
    | (cases h <;> exact e0)
    | (obtain ⟨_, _, _, h⟩ := bind_ok' h)
    | (split at h)

theorem ConnectEnd.lift {ctx : Context} {a id file task entry bytes o last}
    (h : ConnectEnd { ctx with answers := a } id file task entry bytes o last) :
    ConnectEnd ctx id file task entry bytes o last := by
  cases h with
  | returns e c S sent k ev out => exact .returns e _ S sent k ev out
  | waits c k ev connecting => exact .waits _ k ev connecting
  | sent peer c dec k ev => exact .sent peer _ dec k ev

set_option hygiene false in
macro "connect_head" : tactic => `(tactic| (
  try dsimp only at ran
  try simp only [Bool.false_eq_true, ite_true, ite_false, ↓reduceIte] at ran
  split at ran
  · cases ran; exact .plain _ rfl rfl
  obtain ⟨c0, c0', g, ran⟩ := bind_ok' ran
  cases g
  split at ran
  · cases ran
  try dsimp only at ran
  try simp only [Bool.false_eq_true, ite_true, ite_false, ↓reduceIte] at ran))

set_option hygiene false in
macro "decode_tail" : tactic => `(tactic| (
  split at ran
  case h_2 => cases ran; exact .plain _ rfl rfl
  rename_i peer dec
  obtain ⟨g1, c1', g1h, ran⟩ := bind_ok' ran
  cases g1h
  obtain ⟨a1, c1, h1, ran⟩ := bind_ok' ran
  rw [errGap_ctx h1] at ran
  apply ConnectEnd.lift (a := c1.answers)
  split at ran
  · cases ran; exact .plain _ rfl rfl
  obtain ⟨u, c3, h3, ran⟩ := bind_ok' ran
  rw [setVsock_run] at h3
  cases h3
  obtain ⟨u, c4, h4, ran⟩ := bind_ok' ran
  rw [emit_run] at h4
  cases h4
  split at ran
  · cases ran
    exact .returns _ _ (connecting ctx.kernel.sockets id peer) _ rfl rfl (.inr ⟨peer, dec, rfl⟩)
  obtain ⟨rfl, rfl⟩ := await_eq ran cur row ph quiet
  exact .sent peer _ dec rfl rfl))

theorem vsock_connect_end {ctx last : Context} {o : Outcome} {file id sock st bytes nb task entry}
    (cur : ctx.kernel.current = some pid1) (row : ctx.kernel.task? pid1 = some task)
    (ph : task.phase = .syscall entry) (quiet : task.signalPending = false)
    (lookup : ctx.kernel.socket? id = some sock) (protocol : sock.protocolState = .vsock st)
    (ran : (Vsock.connect file id sock st bytes nb).run ctx = .ok (o, last)) :
    ConnectEnd ctx id file task entry bytes o last := by
  unfold Vsock.connect at ran
  cases st with
  | connected peer q =>
    try dsimp only at ran
    try simp only [Bool.false_eq_true, ite_true, ite_false, ↓reduceIte] at ran
    first
      | (split at ran <;> (cases ran; exact .plain _ rfl rfl))
      | (cases ran; exact .plain _ rfl rfl)
  | unconnected => connect_head; decode_tail
  | connecting p =>
    connect_head
    split at ran
    · cases ran; exact .plain _ rfl rfl
    try dsimp only at ran
    try simp only [Bool.false_eq_true, ite_true, ite_false, ↓reduceIte] at ran
    obtain ⟨rfl, rfl⟩ := await_eq ran cur row ph quiet
    exact .waits _ rfl rfl ⟨sock, p, lookup, protocol⟩
  | failed peer e =>
    connect_head
    split at ran
    · cases ran; exact .plain _ rfl rfl
    try dsimp only at ran
    try simp only [Bool.false_eq_true, ite_true, ite_false, ↓reduceIte] at ran
    obtain ⟨u, c3, h3, ran⟩ := bind_ok' ran
    rw [setVsock_run] at h3
    cases h3
    cases ran
    exact .returns _ _ _ [] rfl (List.append_nil _).symm (.inl rfl)

open Files in
theorem ng_modify (f : Context → Context) : NoGrowth (modify f : SysM Unit) :=
  fun _ _ _ _ _ h => by cases h

open Files in
theorem ng_setVsock (id st) : NoGrowth (setVsock id st) := fun c _ _ _ _ h => by
  rw [setVsock_run] at h; cases h

open Files in
theorem ng_emit (id out) : NoGrowth (Network.emit id out) := fun c _ _ _ _ h => by
  rw [emit_run] at h; cases h

set_option hygiene false in
local macro "ng_step" : tactic => `(tactic|
  (try dsimp only) <;> first
  | exact Files.NoGrowth.answer
  | exact Files.NoGrowth.get
  | exact Files.NoGrowth.missing
  | exact Files.NoGrowth.invalid
  | apply Files.NoGrowth.gap
  | apply Files.NoGrowth.invariant
  | apply Files.NoGrowth.pure
  | apply ng_modify
  | apply ng_setVsock
  | apply ng_emit
  | apply Files.NoGrowth.branch
  | refine Files.NoGrowth.dependent (fun _ => ?_) (fun _ => ?_)
  | refine Files.NoGrowth.bind ?_ (fun _ => ?_)
  | (split))

theorem ng_errAns (L : List Errno) : Files.NoGrowth (readErrorAnswer? L) := by
  unfold readErrorAnswer?
  repeat' ng_step

theorem ng_extra {α} : Files.NoGrowth (throw (.input .extra) : SysM α) := fun _ _ _ _ _ h => by cases h

theorem ng_env {α} (msg : String) : Files.NoGrowth (throw (.environment msg) : SysM α) :=
  fun _ _ _ _ _ h => by cases h

theorem ng_errGap (E U : List Errno) (g : String) : Files.NoGrowth (readErrorAnswerOrGap? E U g) := by
  unfold readErrorAnswerOrGap? noAnswerLeft
  repeat' first | exact ng_extra | apply ng_env | ng_step

theorem ng_task : Files.NoGrowth getCurrentTask := by
  unfold getCurrentTask
  repeat' ng_step

theorem ng_block (w : Wait) : Files.NoGrowth (block w) := by
  unfold block getSyscallEntry modifyCurrentTask getCurrentTask getCurrent modifyKernel setKernel
  repeat' ng_step

theorem ng_await (file : OpenFileId) : Files.NoGrowth (await file) := by
  first | unfold await | dsimp only [await]
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Socket.Vsock `LinuxUser.Syscalls.Socket.Vsock.awaitConnection))))
  repeat' first | apply ng_task | apply ng_block | ng_step

theorem vsock_connect_no_growth (file id sock st bytes nb) :
    Files.NoGrowth (Vsock.connect file id sock st bytes nb) := by
  unfold Vsock.connect
  repeat' first | apply ng_errGap | apply ng_await | apply ng_task | apply ng_block | ng_step

end ProvableZdr.Gate.Proof.Boot.K2c
