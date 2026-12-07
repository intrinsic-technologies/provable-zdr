import ProvableZdr.Gate.Proof.Machine.KernelFrame.Reply
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Resume

/-! # A resume walk for signal-view predicates

Copy of `Sub/KfFields/RetryWalk.lean` (in the main proof), changed in three places so that a
predicate on signal views can be carried:
- `Property.task` asks that the new task row keeps the old row's queues, wake flag and mask, and
  is active only if the old row was;
- `Property.queue` asks that the queued signal is blocked in the receiving row, and
  `Property.fatal` is the group exit of a live group other than init's, over all its threads;
- the generic `SIGPIPE` step is replaced by `signalCurrent`, which sends to the current task as
  `Stream.brokenPipe` and `Pipe.writePass` do; there a queued `SIGPIPE` is blocked
  (`prepare_queued_blocked`, under `Files.DeliveryReady`). -/

namespace ProvableZdr.Gate.Proof.Sub.KfChild.CalmWalk
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs
open KernelFrame LinuxUser.Syscalls Walk LinuxUser.Syscalls.Socket
open Files.WriteActions.KernelKeeps

private theorem run_pure_eq {α : Type} {x y : α} {c n : Context}
    (h : (StateT.pure x : SysM α).run c = .ok (y, n)) : x = y ∧ c = n := by
  cases h; exact ⟨rfl, rfl⟩

/-- A `SIGPIPE` that the current Walk.task sends to itself and that takes the queued Walk.branch is
blocked: unblocked, a default disposition kills, and an ignored one is dropped. -/
theorem prepare_queued_blocked {c next : Context} {tid : Tid} {receiver : Task} {info : Signal.Info}
    (ready : Files.DeliveryReady c.kernel) (cur : c.kernel.current = some tid)
    (got : (SendSignal.prepare tid receiver Signal.SIGPIPE Signal.SI_USER).run c = .ok (.queued info, next)) :
    Signal.member receiver.blockedSignals Signal.SIGPIPE = true := by
  cases unblocked : Signal.member receiver.blockedSignals Signal.SIGPIPE
  case true => rfl
  exfalso
  unfold SendSignal.prepare at got
  obtain ⟨c0, m0, rget, got⟩ := run_bind_ok got
  simp only [StateT.run_get, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at rget
  obtain ⟨e0, e0'⟩ := rget
  subst c0; subst m0
  obtain ⟨sender, m1, rsend, got⟩ := run_bind_ok got
  obtain ⟨e1, curTask⟩ := run_getCurrentTask rsend
  subst m1
  obtain ⟨process, m2, rproc, got⟩ := run_bind_ok got
  have procOk : c.kernel.currentProcess? = some process ∧ m2 = c := by
    unfold getProcess at rproc
    simp only [StateT.run_bind, StateT.run_get, pure_bind] at rproc
    split at rproc
    · rename_i value hv
      obtain ⟨a, b⟩ := run_pure_eq rproc
      subst a; subst b
      exact ⟨hv, rfl⟩
    · cases rproc
  obtain ⟨curProc, e2⟩ := procOk
  subst m2
  split at got
  · cases got
  rename_i alive
  obtain ⟨discard, m3, rdisc, got⟩ := run_bind_ok got
  have discOk : discard = false ∧ m3 = c := by
    unfold SendSignal.discardInitStop at rdisc
    have stop : (Signal.SIGPIPE != Signal.SIGSTOP) = true := by decide
    simp only [stop, Bool.true_or, ite_true] at rdisc
    obtain ⟨a, b⟩ := run_pure_eq rdisc
    exact ⟨a.symm, b.symm⟩
  obtain ⟨e3, e3'⟩ := discOk
  subst discard; subst m3
  simp only [Bool.false_eq_true, ite_false] at got
  obtain ⟨action, m4, ract, got⟩ := run_bind_ok got
  have actOk : action = process.action Signal.SIGPIPE ∧ m4 = c := by
    unfold SendSignal.action at ract
    have notStop : (Signal.defaultAction Signal.SIGPIPE == Signal.DefaultAction.stop ||
      Signal.SIGPIPE == Signal.SIGCONT) = false := by decide
    have killable : Signal.unblockable Signal.SIGPIPE = false := by decide
    simp only [notStop, Bool.false_eq_true, ite_false, killable] at ract
    obtain ⟨a, b⟩ := run_pure_eq ract
    exact ⟨a.symm, b.symm⟩
  obtain ⟨e4, e4'⟩ := actOk
  subst action; subst m4
  obtain ⟨ign, m5, rign, got⟩ := run_bind_ok got
  unfold SendSignal.ignored at rign
  simp only [unblocked, Bool.false_eq_true, ite_false] at rign
  have groupRow : ∃ pid, c.kernel.process? pid = some process := by
    simp only [KernelData.currentProcess?, curTask, Option.bind_some] at curProc
    exact ⟨_, curProc⟩
  obtain ⟨pid, groupHit⟩ := groupRow
  have notKill : (sender.process == ProcessId.namespaceInit && Signal.SIGPIPE == Signal.SIGKILL) = false := by
    have : (Signal.SIGPIPE == Signal.SIGKILL) = false := by decide
    simp [this]
  split at got
  · obtain ⟨a, _⟩ := run_pure_eq got; cases a
  rename_i notIgn
  have handler : (process.action Signal.SIGPIPE).handler = Signal.SIG_DFL := by
    rcases ready.actions pid process groupHit Signal.SIGPIPE with dfl | ign'
    · exact dfl
    · exfalso
      split at rign
      · obtain ⟨a, _⟩ := run_pure_eq rign; exact notIgn a.symm
      · rw [notKill] at rign
        simp only [Bool.false_eq_true, ite_false] at rign
        obtain ⟨a, _⟩ := run_pure_eq rign
        apply notIgn
        rw [← a]
        simp [Signal.Action.ignores, ign']
  split at got
  · obtain ⟨a, _⟩ := run_pure_eq got; cases a
  obtain ⟨entry, m6, rentry, got⟩ := run_bind_ok got
  cases entry with
  | error err => obtain ⟨a, _⟩ := run_pure_eq got; cases a
  | ok info' =>
    simp only [pure_bind] at got
    split at got
    · obtain ⟨a, _⟩ := run_pure_eq got; cases a
    · rename_i notFatal
      apply notFatal
      have alive' : receiver.exitWork.isNone = true := by
        cases w : receiver.exitWork <;> simp_all
      have term : (Signal.defaultAction Signal.SIGPIPE == Signal.DefaultAction.terminate false) = true := by decide
      simp [KernelData.wantsSignal, alive', unblocked, cur, handler, term]

/-- Primitive changes made inside a gate wait. The slot for reaping allows a
proof to reason about the surviving Walk.process rows without assuming a wait target. -/
class Property (F : KernelData → Prop) : Prop where
  tables {k u : KernelData} : F k → u.tasks = k.tasks → u.spaces = k.spaces →
    u.fileSystem = k.fileSystem → u.backing = k.backing → u.hostFacts = k.hostFacts → u.processes = k.processes → F u
  task {k : KernelData} {i t a} : F k → k.task? i = some t → a.holdsResources = true →
    a.space = t.space → a.process = t.process → a.pendingSignals = t.pendingSignals →
    a.sharedSignalWake = t.sharedSignalWake → a.blockedSignals = t.blockedSignals →
    (a.exitWork = none → t.exitWork = none) → F (k.setTask i a)
  stores {k u} : F k → StoreEdits k u → F u
  queue {k} (id : Tid) (info : Signal.Info) : F k →
    (∀ t, k.task? id = some t → Signal.member t.blockedSignals info.number = true) →
    F (k.modifyTask id fun t => {t with pendingSignals := t.pendingSignals ++ [info]})
  fatal {k} (pid : ProcessId) (proc : Process) (status : ExitStatus) : F k → k.process? pid = some proc →
    pid ≠ .namespaceInit → (k.task? pid1).map Task.process = some .namespaceInit →
    (∃ id t, k.task? id = some t ∧ t.process = pid) →
    F (VM.startGroupExitMembers k pid proc status (k.threadsInOrder pid))
  reap {k} (pid parent : ProcessId) (total : ResourceUsage) : F k →
    F ((k.reapProcess pid).modifyProcess parent fun p => {p with reapedUsage := p.reapedUsage.add total})
  grow {k id a n m} : k.mappingAt? id ((a+n)*BackingStore.pageSize) = some m → F k →
    F (StackGrowth.grow k id a n m.permissions m.kind)

abbrev State (F : KernelData → Prop) (k : KernelData) :=
  F k ∧ Files.DeliveryReady k ∧ VM.NoKvm k ∧ OnlyVsockSockets k
abbrev Keeps (F : KernelData → Prop) {α : Type} (op : SysM α) := Files.WriteActions.KernelKeeps (State F) op
variable {F : KernelData → Prop} [rules : Property F]
include rules

theorem tables {k u : KernelData} (h : State F k)
    (tasks : u.tasks = k.tasks := by rfl) (spaces : u.spaces = k.spaces := by rfl)
    (ready : Files.DeliveryReady u := by exact ⟨h.2.1.root,h.2.1.init,h.2.1.actions⟩)
    (free : VM.NoKvm u := by first | exact ⟨h.2.2.1.files,h.2.2.1.vms⟩ | exact VM.noKvm_mapEpolls h.2.2.1 _)
    (sock : OnlyVsockSockets u := by exact h.2.2.2) (fs : u.fileSystem = k.fileSystem := by rfl)
    (backing : u.backing = k.backing := by rfl)
    (host : u.hostFacts = k.hostFacts := by rfl) (groups : u.processes = k.processes := by rfl) : State F u :=
  ⟨rules.tables h.1 tasks spaces fs backing host groups, ready, free, sock⟩

private theorem setTask {k : KernelData} {i t} (h : State F k) (row : k.task? i = some t)
    (a : Task) (live : a.holdsResources = true) (active : a.exitWork = none → t.exitWork = none)
    (space : a.space = t.space := by rfl) (process : a.process = t.process := by rfl)
    (pending : a.pendingSignals = t.pendingSignals := by rfl)
    (wake : a.sharedSignalWake = t.sharedSignalWake := by rfl)
    (mask : a.blockedSignals = t.blockedSignals := by rfl) :
    State F (k.setTask i a) := by
  refine ⟨rules.task h.1 row live space process pending wake mask active, ⟨h.2.1.root, ?_, h.2.1.actions⟩,
    ⟨h.2.2.1.files,h.2.2.1.vms⟩, h.2.2.2⟩
  rw [task?_setTask]
  split
  · subst i; simpa only [row, Option.map_some, process] using h.2.1.init
  · exact h.2.1.init

theorem stores {k u : KernelData} (h : State F k) (edits : StoreEdits k u) : State F u := by
  have held := rules.stores h.1 edits
  cases Procs.MemoryFrame.of_stores edits
  exact ⟨held, ⟨h.2.1.root,h.2.1.init,h.2.1.actions⟩, ⟨h.2.2.1.files,h.2.2.1.vms⟩, h.2.2.2⟩

omit rules in
theorem read {α : Type} {act : SysM α} (r : Reads act) : Keeps F act :=
  fun h ran => r ran ▸ h

theorem block (w : Wait) : Keeps F (Syscalls.block w) := by
  intro c last out h ran
  obtain ⟨_, i, t, e, sel, row, phase, eq⟩ := Contracts.Attempt.block_run_frame ran
  rw [eq]; exact setTask h row _ rfl (fun _ => by simp [Task.exitWork, phase])

omit rules in
private theorem inspect {P : KernelData → Prop} {α} {f : Context → SysM α}
    (rest : ∀ c, P c.kernel → Files.WriteActions.KernelKeeps P (f c)) :
    Files.WriteActions.KernelKeeps P (get >>= f) :=
  fun {ctx _ _} h ran => rest ctx h h (by simpa only [StateT.run_bind, StateT.run_get, pure_bind] using ran)

omit rules in
private theorem put {P : KernelData → Prop} {k : KernelData} (h : P k) : Files.WriteActions.KernelKeeps P (setKernel k) := by
  rintro _ _ _ _ ⟨⟩; exact h

local macro "copy_step" : tactic => `(tactic| (try dsimp only) <;> first
  | with_reducible exact getState
  | with_reducible exact answer
  | with_reducible apply Files.WriteActions.KernelKeeps.ret (base := (State F))
  | with_reducible apply Files.WriteActions.KernelKeeps.stop (base := (State F))
  | with_reducible apply Files.WriteActions.KernelKeeps.branch (base := (State F))
  | with_reducible apply Files.WriteActions.KernelKeeps.access (base := (State F))
  | with_reducible refine seq ?_ (fun _ => ?_)
  | split)

private theorem scalar {ctx last : Context} {n addr value b}
    (ran : ((privconst% LinuxUser.Syscalls.UserMemory LinuxUser.Syscalls.writeUserScalar) n addr value).run ctx = .ok (b, last)) (held : State F ctx.kernel) : State F last.kernel := by
  have failed : Files.WriteActions.KernelKeeps (State F) (failStore addr n) := by
    rintro c _ _ prior ⟨⟩
    exact stores prior (.failedStore _ _ _)
  apply (show Files.WriteActions.KernelKeeps (State F) ((privconst% LinuxUser.Syscalls.UserMemory LinuxUser.Syscalls.writeUserScalar) n addr value) from ?_) held ran
  rw [ProvableZdr.Gate.LinuxLemmas.writeUserScalar_def]
  with_reducible refine seq (access ..) (fun _ => ?_)
  with_reducible apply inspect
  intro mid prior
  dsimp only
  split
  · rename_i u stored
    split at stored <;> try contradiction
    repeat' first
      | with_reducible apply put (stores prior (.copy stored))
      | with_reducible exact failed
      | with_reducible apply Files.WriteActions.KernelKeeps.succeeds (base := (State F))
      | copy_step
  · exact seq failed (fun _ => ret _)

/-- The copy-out itself (`writeUserBytesEnd`, lean-x86), complete or partial. -/
private theorem ended (addr : BitVec 64) (bytes : List UInt8) (n : Nat) (full : Bool) :
    Files.WriteActions.KernelKeeps (State F) (writeUserBytesEnd addr bytes n full) := by
  have space : Files.WriteActions.KernelKeeps (State F) getAddressSpace := by unfold getAddressSpace; repeat' copy_step
  have shortFault (n m) : Files.WriteActions.KernelKeeps (State F) (checkShortCopyFault n m) := by
    unfold checkShortCopyFault; repeat' copy_step
  unfold writeUserBytesEnd
  repeat' first
    | (apply put; exact stores (by assumption) (.copy (by assumption)))
    | with_reducible apply shortFault
    | with_reducible exact space
    | with_reducible apply inspect; intro c old
    | copy_step

/-- Any successful byte copy-out, including a partial store. -/
theorem write {ctx last : Context} {addr bytes full value}
    (ran : (writeUserBytes addr bytes full).run ctx = .ok (value, last)) (held : State F ctx.kernel) : State F last.kernel := by
  have counted (n) : Files.WriteActions.KernelKeeps (State F) (writeUserBytesWithCount addr bytes n full) := by
    unfold writeUserBytesWithCount
    repeat' first | with_reducible apply ended | copy_step
  apply (show Files.WriteActions.KernelKeeps (State F) (writeUserBytes addr bytes full) from ?_) held ran
  unfold writeUserBytes
  repeat' first | with_reducible apply counted | copy_step

omit rules in
private theorem loop {α β : Type} (xs : List α) (z : β) (f : α → β → SysM (ForInStep β))
    (each : ∀ x a, (Keeps F) (f x a)) : Keeps F (forIn xs z f) := by
  induction xs generalizing z with
  | nil => exact Files.WriteActions.KernelKeeps.ret (base := (State F)) z
  | cons x xs ih =>
    rw [List.forIn_cons]
    apply Files.WriteActions.KernelKeeps.seq (base := (State F)) (each x z)
    rintro (_ | _) <;> first | exact Files.WriteActions.KernelKeeps.ret _ | exact ih _
omit rules in
private theorem range {β : Type} (r : Std.Legacy.Range) (z : β) (f : Nat → β → SysM (ForInStep β))
    (each : ∀ i a, (Keeps F) (f i a)) : Keeps F (forIn r z f) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']; exact loop _ z f each

local macro "page_walk" : tactic => `(tactic| (try dsimp only) <;> first
  | with_reducible exact read Walk.Reads.getState
  | with_reducible exact read Walk.Reads.task
  | with_reducible exact read Walk.Reads.answer
  | with_reducible apply Files.WriteActions.KernelKeeps.ret
  | with_reducible apply Files.WriteActions.KernelKeeps.stop
  | with_reducible apply Files.WriteActions.KernelKeeps.branch
  | with_reducible refine Files.WriteActions.KernelKeeps.seq ?_ (fun _ => ?_)
  | with_reducible refine loop _ _ _ (fun _ _ => ?_)
  | with_reducible refine range _ _ _ (fun _ _ => ?_)
  | split)

private theorem signalCurrent {β : Type} (f : Outcome → SysM β) (rest : ∀ o, Keeps F (f o)) :
    Keeps F (getCurrent >>= fun target => getCurrentTask >>= fun receiver =>
      Tkill.send target receiver Signal.SIGPIPE Signal.SI_USER >>= f) := by
  intro c0 last0 out0 h ran0
  obtain ⟨target, c1, rcur, ran1⟩ := run_bind_ok ran0
  obtain ⟨e1, cur⟩ := run_getCurrent rcur
  rw [e1] at ran1
  obtain ⟨receiver, c2, rtask, ran2⟩ := run_bind_ok ran1
  obtain ⟨e2, row⟩ := run_getCurrentTask rtask
  rw [e2] at ran2
  obtain ⟨o, cs, ran, rest_ran⟩ := run_bind_ok ran2
  refine rest o ?_ rest_ran
  have hit : c0.kernel.task? target = some receiver := by
    simpa [KernelData.currentTask?, cur] using row
  have ready := ((Walk.Ends.signal h.2.1 target receiver Signal.SIGPIPE Signal.SI_USER (.refl _) ran).1).ready h.2.1
  unfold Tkill.send at ran
  obtain ⟨delivery, mid, prep, tail⟩ := run_bind_ok ran
  have eq := io_prepare_kernel (Or.inl rfl) target receiver Signal.SI_USER c0 mid delivery prep
  have m : State F mid.kernel := eq.symm ▸ h
  cases delivery with
  | dropped _ => cases tail; exact m
  | queued info =>
    have blocked := prepare_queued_blocked h.2.1 cur prep
    have number := prepare_queued_number prep
    obtain ⟨_, next, queue, fin⟩ := run_bind_ok tail
    cases fin; cases queue
    refine ⟨rules.queue target info m.1 (fun t found => ?_), ready, ⟨m.2.2.1.files,m.2.2.1.vms⟩,m.2.2.2⟩
    rw [eq, hit] at found
    cases found
    rw [number]; exact blocked
  | fatal =>
    obtain ⟨caller, next, get, body⟩ := run_bind_ok tail
    obtain ⟨rfl, curT⟩ := run_getCurrentTask get
    have callerRow : ∃ id, next.kernel.task? id = some caller := by
      cases hc : next.kernel.current with
      | none => simp [KernelData.currentTask?, hc] at curT
      | some id => exact ⟨id, by simpa [KernelData.currentTask?, hc] using curT⟩
    change (Exit.fatal caller.process _).run next = _ at body
    obtain ⟨init, hit, group⟩ := Option.map_eq_some_iff.mp m.2.1.init
    have fs := Files.fatal_with_init m.2.1.root ⟨init,hit,group⟩ body
    by_cases same : caller.process = .namespaceInit
    · rw [same] at body
      unfold Exit.fatal at body
      simp only [StateT.run_bind,StateT.run_get,pure_bind,Files.check_init_exit_eq,m.2.1.root] at body
      contradiction
    have free := (InitSame.fatal_child ⟨init,hit,group⟩ same body).noKvm m.2.2.1
    have sock : OnlyVsockSockets cs.kernel := fun id s got => m.2.2.2 id s (by
      simpa only [KernelData.socket?,fs.sockets] using got)
    have ok : caller.process.requireNotGlobalInit next.kernel.hostFacts.nestedPidNamespace = .ok () := by
      simp [ProcessId.requireNotGlobalInit,same]
    cases hp : next.kernel.process? caller.process with
    | none =>
      unfold Exit.fatal at body
      simp only [StateT.run_bind, StateT.run_get, pure_bind, Files.check_init_exit_eq, ok, liftRequire,
        StateT.run_pure, Files.commit_group_eq, hp] at body
      contradiction
    | some proc =>
      have peer := ChildKept.fewer_threads hit (fun eq => same (eq.symm.trans group))
      rw [fatal_run_with_peer _ hp (Nat.ne_of_lt peer) ok] at body
      cases body
      obtain ⟨cid, crow⟩ := callerRow
      exact ⟨rules.fatal _ _ _ m.1 hp same m.2.1.init ⟨cid, caller, crow, rfl⟩, ready, free, sock⟩

/-- `scatterWithCount` takes the copy count and stores each buffer with `writeUserBytesEnd`
(lean-x86). -/
private theorem scatterCount (buffers : List UserBuffer) (bytes : List UInt8) (count : Nat) :
    (Keeps F) (LinuxUser.Syscalls.Files.scatterWithCount buffers bytes count) := by
  unfold LinuxUser.Syscalls.Files.scatterWithCount
  repeat' first | with_reducible apply ended | page_walk

omit rules in
private theorem discarded {α : Type} {op : SysM α} (h : Keeps F op) : Keeps F (discard op) := by
  rw [show Functor.discard op = (op >>= fun _ => pure ()) from rfl]
  exact Files.WriteActions.KernelKeeps.seq h (fun _ => Files.WriteActions.KernelKeeps.ret _)

omit rules in
private theorem readCount : Keeps F LinuxUser.Syscalls.readCount := by
  apply read; unfold LinuxUser.Syscalls.readCount; repeat' reads_step

omit rules in
private theorem socketHeld (file : OpenFileId) : Keeps F
    ((privconst% LinuxUser.Syscalls.Socket.Vsock LinuxUser.Syscalls.Socket.Vsock.held) file) := by
  apply read
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Socket.Vsock `LinuxUser.Syscalls.Socket.Vsock.held))))
  unfold heldSocket
  repeat' reads_step
  all_goals rintro _ _ _ ⟨⟩; rfl

private theorem setVsock (id : SocketId) (st : LinuxUser.Socket.VsockState) : Keeps F
    ((privconst% LinuxUser.Syscalls.Socket.Vsock LinuxUser.Syscalls.Socket.Vsock.setState) id st) := by
  intro c last v h ran
  have sk := Files.PreservesProtocols.setState id st h.2.2.2 ran
  cases ran; exact tables h (sock := sk)

private theorem socketWait (it : SocketTransfer) (wait : VsockWait) : Keeps F
    ((privconst% LinuxUser.Syscalls.Socket.Vsock LinuxUser.Syscalls.Socket.Vsock.waitFor) it wait) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Socket.Vsock `LinuxUser.Syscalls.Socket.Vsock.waitFor))))
  repeat' first | with_reducible apply block | page_walk

private theorem connect (file : OpenFileId) (intr : Bool) : Keeps F (Vsock.resumeConnect file intr) := by
  unfold Vsock.resumeConnect
  repeat' first
    | with_reducible apply socketHeld
    | with_reducible apply setVsock
    | with_reducible apply block
    | page_walk

theorem receive (it : SocketTransfer) (resuming : Bool) : Keeps F (Vsock.receive it resuming) := by
  unfold Vsock.receive
  repeat' first
    | with_reducible apply socketHeld
    | with_reducible apply socketWait
    | with_reducible apply setVsock
    | with_reducible exact readCount
    | with_reducible apply scatterCount
    | page_walk

private theorem resumeReceive (it : SocketTransfer) (intr : Bool) :
    (Keeps F) (Vsock.resumeTransfer it false intr) := by
  unfold Vsock.resumeTransfer
  simp only [Bool.false_eq_true, ite_false]
  repeat' first | with_reducible apply receive | with_reducible apply socketHeld | page_walk
omit rules in
private theorem readBuffers (buffers : List UserBuffer) (n : Nat) (fault : Option Nat) :
    (Keeps F) (LinuxUser.Syscalls.Files.readBuffers buffers n fault) := by
  have access (a addr len) : Keeps F (checkUserAccess a addr len) :=
    read fun run => Contracts.Attempt.checkUserAccess_keeps _ _ _ _ _ _ run
  unfold LinuxUser.Syscalls.Files.readBuffers
  repeat' first | with_reducible apply access | with_reducible exact read Reads.space | page_walk

omit rules in
private theorem current : Keeps F getCurrent := by
  apply read; unfold getCurrent; repeat' reads_step

private theorem brokenPipe (n : Nat) (flags : BitVec 32) : Keeps F (Stream.brokenPipe n flags) := by
  unfold Stream.brokenPipe
  repeat' first | with_reducible refine signalCurrent _ (fun _ => ?_) | with_reducible exact current | page_walk

/-- `Vsock.send` (lean-x86): no resume flag, outputs through `Network.emit`. -/
theorem send (it : SocketTransfer) : Keeps F (Vsock.send it) := by
  have emit (id output) : Keeps F (Socket.Network.emit id output) := by
    unfold Socket.Network.emit; rintro _ _ _ h ⟨⟩; exact h
  have peek (n) : Keeps F (LinuxUser.Syscalls.peekAnswers n) := by
    apply read; unfold LinuxUser.Syscalls.peekAnswers; repeat' reads_step
  have gather (bs n) : Keeps F (Message.gather bs n) := by
    unfold Message.gather
    repeat' first
      | with_reducible apply discarded
      | with_reducible apply peek
      | with_reducible apply readBuffers
      | with_reducible apply read (Reads.succeeds _)
      | page_walk
  unfold Vsock.send
  repeat' first
    | with_reducible apply socketHeld
    | with_reducible apply brokenPipe
    | with_reducible apply read (Reads.errors _)
    | with_reducible apply gather
    | with_reducible apply emit
    | with_reducible apply setVsock
    | with_reducible apply socketWait
    | page_walk

private theorem resumeSend (it : SocketTransfer) (intr : Bool) : Keeps F (Vsock.resumeTransfer it true intr) := by
  unfold Vsock.resumeTransfer
  simp only [ite_true]
  repeat' first | with_reducible apply send | page_walk
omit rules in
private theorem getPipe (f : OpenFileId) : Keeps F
    ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.getPipe) f) := by
  apply read
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.getPipe))))
  repeat' reads_step

omit rules in
private theorem pipeOf (id : PipeId) : Keeps F
    ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.pipeOf) id) := by
  apply read
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.pipeOf))))
  repeat' reads_step

private theorem setPipe (id : PipeId) (p : LinuxUser.Pipe) : Keeps F
    ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.setPipe) id p) := by
  rintro _ _ _ h ⟨⟩; exact tables h

private theorem notifyReaders (id : PipeId) : Keeps F
    ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.notifyReaders) id) := by
  rintro _ _ _ h ⟨⟩; exact tables h

private theorem notifyWriters (id : PipeId) : Keeps F
    ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.notifyWriters) id) := by
  rintro _ _ _ h ⟨⟩; exact tables h

private theorem notifyAfterWrite (id : PipeId) (first : Bool) : Keeps F
    ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.notifyAfterWrite) id first) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.notifyAfterWrite))))
  repeat' first | with_reducible apply notifyReaders | with_reducible apply notifyWriters | page_walk

set_option maxHeartbeats 1500000 in
theorem writePass (file : OpenFileId) (opened : OpenFile) (id : PipeId) (buffers : List UserBuffer)
    (count written : Nat) (first : Bool) : Keeps F
    ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.writePass) file opened id buffers count written first) := by
  have discardAnswer : Keeps F (discard readAnswer) := by
    rintro ⟨k, answers, events, failed, cpu⟩ _ _ st run
    cases answers <;> cases run; exact st
  have writeChoice (n : Nat) : Keeps F (Pipe.WriteChoice.read n) := by
    have peek (m : Nat) : Reads (LinuxUser.Syscalls.peekAnswers m) := by
      unfold LinuxUser.Syscalls.peekAnswers; repeat' reads_step
    have drop : Reads (discard readAnswer) := Walk.Reads.discard Walk.Reads.answer
    apply read; unfold Pipe.WriteChoice.read
    repeat' first | with_reducible exact peek _ | with_reducible exact drop | reads_step
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.writePass))))
  repeat' first
    | with_reducible apply pipeOf
    | with_reducible refine signalCurrent _ (fun _ => ?_)
    | with_reducible apply current
    | with_reducible apply notifyAfterWrite
    | with_reducible apply notifyReaders
    | with_reducible exact discardAnswer
    | with_reducible apply writeChoice
    | with_reducible apply readBuffers
    | with_reducible apply setPipe
    | with_reducible apply block
    | page_walk

private theorem resumeWrite (file : OpenFileId) (buffers : List UserBuffer) (count written : Nat) :
    (Keeps F) (Pipe.resumeWrite file buffers count written) := by
  unfold Pipe.resumeWrite
  repeat' first | with_reducible apply getPipe | with_reducible apply writePass | page_walk

private theorem readPass (file : OpenFileId) (opened : OpenFile) (id : PipeId) (bs : List UserBuffer)
    (n : Nat) (first : Bool) : Keeps F ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.readPass)
      file opened id bs n first) := by
  have ofCount (a c : Nat) : Keeps F (Pipe.ReadChoice.ofCount a c) := by
    apply read; unfold Pipe.ReadChoice.ofCount; repeat' reads_step
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.readPass))))
  repeat' first
    | with_reducible apply getPipe
    | with_reducible apply pipeOf
    | with_reducible apply block
    | with_reducible exact readCount
    | with_reducible apply ofCount
    | with_reducible apply discarded
    | with_reducible apply scatterCount
    | with_reducible apply setPipe
    | with_reducible apply notifyWriters
    | with_reducible apply notifyReaders
    | page_walk

theorem readIterator (file : OpenFileId) (opened : OpenFile) (id : PipeId) (bs : List UserBuffer) (n : Nat) :
    (Keeps F) ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.readIterator) file opened id bs n) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.readIterator))))
  repeat' first | with_reducible apply readPass | with_reducible apply pipeOf | page_walk

private theorem pipeRead (file : OpenFileId) (bs : List UserBuffer) (n : Nat) : Keeps F (Pipe.resumeRead file bs n) := by
  unfold Pipe.resumeRead
  repeat' first | with_reducible apply getPipe | with_reducible apply readPass | page_walk

private theorem interruptRead (file : OpenFileId) : Keeps F (Pipe.interruptRead file) := by
  unfold Pipe.interruptRead
  repeat' first | with_reducible apply getPipe | with_reducible apply pipeOf | page_walk

private theorem interruptWrite (file : OpenFileId) (written : Nat) : Keeps F (Pipe.interruptWrite file written) := by
  unfold Pipe.interruptWrite
  repeat' first
    | with_reducible apply getPipe | with_reducible apply pipeOf
    | with_reducible apply notifyAfterWrite | page_walk

private theorem sleepInterrupt (timer : Sleep) : Keeps F (Time.Nanosleep.interrupt timer) := by
  have clock (cl : Clock) : Keeps F (Time.readTime cl) := by
    intro c last out h ran
    obtain ⟨_,eq⟩ := Contracts.Sink.read_time_kernel ran
    rw [eq]; exact tables h
  have bytes (addr bs full) : Keeps F (writeUserBytes addr bs full) := fun h ran => write ran h
  unfold Time.Nanosleep.interrupt
  cases timer.remainder <;> repeat' first | with_reducible apply bytes | with_reducible apply clock | page_walk

theorem doWait (target : WaitTarget) (address usage : BitVec 64) (nohang : Bool) : Keeps F
    ((privconst% LinuxUser.Syscalls.Wait4 LinuxUser.Syscalls.Wait4.doWait) target address usage nohang) := by
  intro c last out h ran
  rw [Contracts.Attempt.doWait_def] at ran
  obtain ⟨caller,mid,get,tail⟩ := run_bind_ok (a := getCurrentTask) ran
  obtain ⟨rfl,_⟩ := run_getCurrentTask get
  have body := Transfers.run_get_bind tail
  have account (pid parent : ProcessId) (total : ResourceUsage) : Keeps F (setKernel
      ((mid.kernel.reapProcess pid).modifyProcess parent (fun p => {p with reapedUsage := p.reapedUsage.add total}))) := by
    rintro _ _ _ _ ⟨⟩
    let k := mid.kernel
    have safe := (Handled.reap k pid).ready h.2.1
    let update (p : Process) := {p with reapedUsage := p.reapedUsage.add total}
    change (State F) ((k.reapProcess pid).modifyProcess parent update)
    refine ⟨?_, (Handled.modifyProcess _ parent update (fun _ => rfl)).ready safe,
      ⟨h.2.2.1.files,h.2.2.1.vms⟩,h.2.2.2⟩
    exact rules.reap pid parent total h.1
  have select {α : Type} (f : α → ProcessId) (hd : α) (tl : List α) : Keeps F (selectChild f hd tl) :=
    read fun run => Contracts.Attempt.selectChild_keeps _ _ _ _ _ _ run
  have usageRead : Keeps F (LinuxUser.Syscalls.Wait4.UsageChoice.read) :=
    read fun run => Contracts.Attempt.readUsage_keeps _ _ _ run
  have status (core st) : Keeps F ((privconst% LinuxUser.Syscalls.Wait4 LinuxUser.Syscalls.Wait4.statusWord) core st) :=
    read fun run => (Contracts.Attempt.statusWord_spec run).1
  have bytes (addr bs full) : Keeps F (writeUserBytes addr bs full) := fun h run => write run h
  have word (addr val) : Keeps F (writeUser32 addr val) := fun h run => scalar (n := 4) run h
  suffices stays : Keeps F _ from stays h body
  repeat' first
    | with_reducible apply account | with_reducible apply select | with_reducible exact usageRead
    | with_reducible apply status | with_reducible apply bytes | with_reducible apply word
    | with_reducible apply block | page_walk

private theorem wait (target : WaitTarget) (address usage : BitVec 64) : Keeps F (Wait4.resume target address usage) :=
  doWait target address usage false

set_option maxHeartbeats 1400000 in
private theorem chosen {tid t e w op} (gate : GateWait w) (pick : Resume.ChosenBody tid t e w op) : Keeps F op := by
  cases w <;> try exact False.elim gate
  case socket w =>
    cases w <;> try exact False.elim gate
    rename_i w
    cases w <;> cases pick <;> rename_i eq <;> cases eq <;> first | apply connect | apply resumeSend | apply resumeReceive
  case pipeRead | pipeReadv | pipeWrite | pipeWritev =>
    cases pick <;> rename_i eq <;> cases eq <;> first | apply interruptRead | apply pipeRead | apply interruptWrite | apply resumeWrite
  case child =>
    cases pick <;> rename_i eq <;> cases eq <;> first | apply Files.WriteActions.KernelKeeps.ret | apply wait
  case pause => cases pick <;> rename_i eq <;> cases eq <;> apply Files.WriteActions.KernelKeeps.ret
  case sleep =>
    cases pick <;> rename_i eq <;> cases eq
    · apply sleepInterrupt
    · intro c last out h ran
      obtain ⟨_,eq⟩ := Contracts.Sink.sleep_resume_time ran
      rw [eq]; exact tables h

theorem releaseOne {k u : KernelData} {file es} (h : State F k)
    (ran : k.releaseOpenFileCheckedE file = .ok (u,es)) : State F u := by
  have ready := (Handled.of_quiet (Quiet.releaseChecked h.2.2.2 ran)).ready h.2.1
  have frame := release_checked_storage h.2.2.1 h.2.2.2 ran
  have quiet := Quiet.releaseChecked h.2.2.2 ran
  exact tables h frame.tasks frame.spaces ready frame.free frame.sockets frame.fs frame.backing quiet.host quiet.processes

private theorem releaseMany {k u : KernelData} {files es} (h : State F k)
    (ran : k.releaseOpenFilesChecked files = .ok (u,es)) : State F u := by
  obtain ⟨fold, -⟩ := KernelData.releaseOpenFilesChecked_ok ran
  exact KernelData.releaseFold_rec (State F) h (fun g file v held gap e => by
    subst e
    exact releaseOne (es := KernelData.releaseOutputs g (g.releaseOpenFile file)) held
      (by rw [KernelData.releaseOpenFileCheckedE_of_gap gap]; rfl)) fold

private theorem traced {k u : KernelData} {tid t e w} (h : State F k) (gate : GateWait w)
    (row : k.task? tid = some t) (phase : t.phase = .blocked e w)
    (trace : Resume.RetryTrace k u tid t e w) : State F u := by
  cases trace with
  | @intro op c mid out committed es pick src ran rec release =>
    have sel : State F {k with current := some tid} := tables h
    have start := setTask sel row {t with phase := Task.Phase.syscall e} rfl
      (fun _ => by simp [Task.exitWork, phase])
    have initial : State F c.kernel := by rw [src]; exact start
    have acted := chosen gate pick initial ran
    have recorded : State F committed := by
      cases rec with
      | returns i r v selected found =>
        -- The recorder no longer checks the row's phase (lean-x86): the body leaves the selected
        -- task live (`LinuxLemmas.ResumeCurrent.returns_live`), as the started task is.
        have live : ∀ s, mid.kernel.currentTask? = some s → s.exitWork = none := by
          refine LinuxLemmas.ResumeCurrent.returns_live gate pick.chosen ?_ ran
          intro s got
          rw [src] at got
          have : (Resume.started k tid t e).currentTask? = some {t with phase := .syscall e} := by
            unfold KernelData.currentTask?
            simp [Resume.started, task?_setTask]
          cases this.symm.trans got
          rfl
        have alive : r.exitWork = none := live r (by
          unfold KernelData.currentTask?
          change mid.kernel.current.bind mid.kernel.task? = _
          rw [selected]
          exact found)
        apply setTask acted found _
        all_goals first
          | (unfold Resume.returnedTask; split <;> rfl)
          | (intro _; exact alive)
          | (intro _; simp_all [Task.exitWork])
      | blocked | exits => exact acted
    let final := {committed with current := Resume.restoredSelection k committed out}
    exact releaseMany (k := final) (tables (k := committed) (u := final) recorded rfl rfl
      ⟨recorded.2.1.root,recorded.2.1.init,recorded.2.1.actions⟩
      ⟨recorded.2.2.1.files,recorded.2.2.1.vms⟩ recorded.2.2.2) release

private theorem completed {tid : Tid} {c last : Context} {v} (h : State F c.kernel)
    (waits : ∀ t e w, c.kernel.task? tid = some t → t.phase = .blocked e w → GateWait w)
    (ran : (withDriverReleaseOnCompletion tid (resumeStep tid)).run c = .ok (v,last)) :
    (State F) last.kernel := by
  unfold withDriverReleaseOnCompletion at ran
  have tail := Transfers.run_get_bind ran
  split at tail
  rotate_left
  · cases tail
  obtain ⟨value,mid,act,tail⟩ := run_bind_ok tail
  obtain ⟨t,e,w,found,phase,_,_,trace⟩ := Resume.resumeStep_trace h.2.1 h.2.2.2 waits act
  have done_ := traced h (waits _ _ _ found phase) found phase trace
  have tail := Transfers.run_get_bind tail
  split at tail
  · obtain ⟨_,next,sweep,fin⟩ := run_bind_ok tail
    cases fin
    change Kvm.releaseUnheld _ mid = .ok (_,_) at sweep
    rw [VM.releaseUnheld_run_of_allKvmReferenced _ _ done_.2.2.1.allKvmReferenced] at sweep
    cases sweep; exact done_
  · cases tail; exact done_


theorem preserve {s u : KernelState} {tid answers es} (mi : MachineInv s)
    (owned : F s.external) (step : Engine.step P s (.resume tid answers) = .next u es) :
    F u.external := by
  obtain ⟨r, ran, rfl⟩ := Resume.resume_cases step
  change F r.kernel
  obtain ⟨_,last,body,kernel⟩ := Resume.run_value ran
  rw [kernel]
  obtain ⟨_, facts⟩ := mi.procs
  unfold Syscalls.resume at body
  apply stack_retries (Q := fun _ k => F k) _ body
  intro c last value grows action
  have ctx := grows.induct_state (A := State F)
    ⟨owned, Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions, mi.pid1.noKvm, mi.sockets⟩ (by
      intro k id start count region upper h
      refine ⟨rules.grow upper h.1, ?_⟩
      unfold StackGrowth.grow; split <;>
        exact ⟨⟨h.2.1.root,h.2.1.init,h.2.1.actions⟩,⟨h.2.2.1.files,h.2.2.1.vms⟩,h.2.2.2⟩)
  exact (completed ctx ((facts.waits.of_tasks grows.quiet.tasks) tid) action).1

end ProvableZdr.Gate.Proof.Sub.KfChild.CalmWalk
