import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.NetworkReadStep
import ProvableZdr.Gate.Proof.MachineProcsTrap
import ProvableZdr.Gate.Proof.Sub.KfChild.CalmWalk

/-! The engine's `writev` (20) on its output pipe, with the socket table replaced. The handler
reads no socket, so it runs the same on either table (`TFQ`, from `NetworkReadNet`). A pipe with
no reader sends the caller `SIGPIPE`: the send drops it, queues it on the caller's row without
marking it pending, or kills the caller's group (`Exit.fatal`), which takes the staged branch
while PID 1 is a task of another group. -/

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.NetworkWritevRun
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.EngineProjection
open LinuxUser.Syscalls LinuxUser.Syscalls.Files LinuxUserProofs.VM NetworkReadNet

variable {F : KernelData → Prop} {S : SocketTable}

/-! ## What the handler keeps -/

/-- `Rows`, with the process table and the host facts. -/
def WRows (k0 k : KernelData) : Prop :=
  Rows k0 k ∧ k.processes = k0.processes ∧ k.hostFacts = k0.hostFacts

/-- After a write that may queue `SIGPIPE` on its caller: the caller's selection, the open
descriptions and the KVM objects are kept, and the caller's row up to its pending signals. -/
def Sig (k0 k : KernelData) : Prop :=
  k.current = k0.current ∧ k.openFiles = k0.openFiles ∧ k.drivers.kvm = k0.drivers.kvm ∧
    ∀ tid t, k0.current = some tid → k0.task? tid = some t →
      ∃ ps, k.task? tid = some {t with pendingSignals := ps} ∧
        ({t with pendingSignals := ps} : Task).signalPending = t.signalPending

/-- What a `writev` leaves: a return with `Sig`, a parked caller, or a group exit. -/
def WDone (k0 : KernelData) : Outcome → KernelData → Prop
  | .returns _, k => Sig k0 k
  | .blocked, k => Parked k0 k
  | .exits, _ => True
  | _, _ => False

/-- PID 1 is a task of the root group, and the caller of another group that the process table
holds; signals are delivered with default dispositions (`Files.DeliveryReady`). -/
structure Peer (k0 : KernelData) : Prop where
  root : ∃ t1, k0.task? pid1 = some t1 ∧ t1.process = .namespaceInit
  caller : ∀ tid t, k0.current = some tid → k0.task? tid = some t →
    t.process ≠ .namespaceInit ∧ ∃ proc, k0.process? t.process = some proc
  ready : Files.DeliveryReady k0

theorem WRows.refl (k : KernelData) : WRows k k := ⟨Rows.refl k,rfl,rfl⟩

theorem rows_task {k0 k : KernelData} (h : Rows k0 k) (id : Tid) : k.task? id = k0.task? id := by
  simp only [KernelData.task?,h.2.1]

theorem WRows.tasks {k0 k : KernelData} (h : WRows k0 k) (id : Tid) : k.task? id = k0.task? id :=
  rows_task h.1 id

theorem rows_sig {k0 k : KernelData} (h : Rows k0 k) : Sig k0 k := by
  refine ⟨h.1,h.2.2.2.1,h.2.2.2.2,fun tid t _ found => ⟨t.pendingSignals,?_,rfl⟩⟩
  rw [rows_task h,found]

theorem WRows.sig {k0 k : KernelData} (h : WRows k0 k) : Sig k0 k := rows_sig h.1

theorem WRows.ready {k0 k : KernelData} (h : WRows k0 k) (r : Files.DeliveryReady k0) : Files.DeliveryReady k := by
  refine ⟨h.2.2 ▸ r.root,by rw [h.tasks]; exact r.init,fun pid p found => r.actions pid p ?_⟩
  unfold KernelData.process? at found ⊢
  rw [← h.2.1]
  exact found

theorem Sig.plain {k0 k : KernelData} (plain : Plain k0) (h : Sig k0 k) : Plain k :=
  fun id f found => plain id f (h.2.1 ▸ found)

theorem WRows.plain {k0 k : KernelData} (plain : Plain k0) (h : WRows k0 k) : Plain k :=
  fun id f found => plain id f (h.1.2.2.2.1 ▸ found)

theorem grow_wrows {k0 k : KernelData} (h : WRows k0 k) (sid : AddressSpaceId) (start count : Nat) p kind :
    WRows k0 (StackGrowth.grow k sid start count p kind) := by
  refine ⟨h.1.trans (grow_rows _ _ _ _ _ _),?_,?_⟩
  all_goals
    unfold StackGrowth.grow
    split
    all_goals first | exact h.2.1 | exact h.2.2

/-! ## Pipe operations for any invariant -/

theorem notifyPipeReaders_plain {k : KernelData} (plain : Plain k) (id : PipeId) (ev : BitVec 32) :
    k.notifyPipeReaders id ev = k := by
  unfold KernelData.notifyPipeReaders
  dsimp only
  rw [readMapEpollsFixed _ plain]

theorem notifyPipeWriters_plain {k : KernelData} (plain : Plain k) (id : PipeId) (ev : BitVec 32) :
    k.notifyPipeWriters id ev = k := by
  unfold KernelData.notifyPipeWriters
  dsimp only
  rw [readMapEpollsFixed _ plain]

/-- An invariant the pipe wake-ups keep. -/
def Wakes (F : KernelData → Prop) : Prop :=
  ∀ k, F k → ∀ id ev, F (k.notifyPipeReaders id ev) ∧ F (k.notifyPipeWriters id ev)

theorem Wakes.of_plain (plain : ∀ k, F k → Plain k) : Wakes F := fun k held id ev =>
  ⟨by rw [notifyPipeReaders_plain (plain k held)]; exact held,
    by rw [notifyPipeWriters_plain (plain k held)]; exact held⟩

theorem Wakes.any : Wakes (fun _ => True) := fun _ _ _ _ => ⟨trivial,trivial⟩

theorem tf_setPipeG (closed : ∀ k id p, F k → F {k with pipes := k.pipes.insert id p}) (id : PipeId)
    (pipe : LinuxUser.Pipe) :
    TF F S ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.setPipe) id pipe)
      ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.setPipe) id pipe) := by
  rw [setPipe_eq]
  exact tf_modifyKernel (fun _ => rfl) fun k held => closed k id pipe held

theorem tf_notifyReadersG (wakes : Wakes F) (id : PipeId) :
    TF F S ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.notifyReaders) id)
      ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.notifyReaders) id) := by
  rw [notifyReaders_eq]
  exact tf_modifyKernel (fun _ => rfl) fun k held => (wakes k held _ _).1

theorem tf_notifyWritersG (wakes : Wakes F) (id : PipeId) :
    TF F S ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.notifyWriters) id)
      ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.notifyWriters) id) := by
  rw [notifyWriters_eq]
  exact tf_modifyKernel (fun _ => rfl) fun k held => (wakes k held _ _).2

expose_eqn LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.notifyAfterWrite as notifyAfterWrite_eq
expose_eqn LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.writePass as writePass_eq

theorem tf_notifyAfterWrite (wakes : Wakes F) (id : PipeId) (first : Bool) :
    TF F S ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.notifyAfterWrite) id first)
      ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.notifyAfterWrite) id first) := by
  rw [notifyAfterWrite_eq]
  repeat' first
    | with_reducible exact tf_notifyReadersG wakes _
    | with_reducible exact tf_notifyWritersG wakes _
    | tf_step

theorem tf_discard {α : Type} {m : SysM α} (h : TF F S m m) : TF F S (discard m) (discard m) := by
  have eq : (discard m : SysM PUnit) = (fun _ => PUnit.unit) <$> m := rfl
  rw [eq]
  exact tf_map _ h

theorem tf_readBuffers (buffers : List UserBuffer) (count : Nat) (fault : Option Nat) :
    TF F S (Files.readBuffers buffers count fault) (Files.readBuffers buffers count fault) := by
  unfold LinuxUser.Syscalls.Files.readBuffers
  repeat' first | with_reducible exact tf_checkUserAccess _ _ _ | tf_step

theorem tf_peekAnswers (count : Nat) : TF F S (peekAnswers count) (peekAnswers count) := by
  unfold LinuxUser.Syscalls.peekAnswers
  repeat' tf_step

/-- The choice of how a pipe write's copies end (lean-x86 `Pipe.WriteChoice.read`). -/
theorem tf_writeChoiceRead (chunks : Nat) :
    TF F S (LinuxUser.Syscalls.Pipe.WriteChoice.read chunks)
      (LinuxUser.Syscalls.Pipe.WriteChoice.read chunks) := by
  unfold LinuxUser.Syscalls.Pipe.WriteChoice.read
  repeat' first | with_reducible exact tf_peekAnswers _ | with_reducible refine tf_discard ?_ | tf_step

/-- The operations of a write pass, for the walker. -/
macro "tfw_step" plain:term:max : tactic => `(tactic| first
  | with_reducible exact tf_pipeOf _
  | with_reducible exact tf_setPipeG (fun _ _ _ h => h) _ _
  | with_reducible exact tf_notifyReadersG (Wakes.of_plain fun _ h => WRows.plain $plain h) _
  | with_reducible exact tf_notifyWritersG (Wakes.of_plain fun _ h => WRows.plain $plain h) _
  | with_reducible exact tf_notifyAfterWrite (Wakes.of_plain fun _ h => WRows.plain $plain h) _ _
  | with_reducible exact tf_readBuffers _ _ _
  | with_reducible exact tf_writeChoiceRead _
  | with_reducible exact tf_importUserIovecs _ _
  | with_reducible refine tf_discard ?_
  | tf_step)

theorem tfq_blockW (k0 : KernelData) (w : Wait) : TFQ (WRows k0) (WDone k0) S (block w) (block w) :=
  tfq_mono (tfq_block k0 w) (fun _ h => h.1) fun o k h => by
    cases o
    case returns v => exact rows_sig h
    case blocked => exact h
    all_goals exact h.elim

theorem tfq_blockW_pure (k0 : KernelData) (w : Wait) :
    TFQ (WRows k0) (WDone k0) S (block w >>= fun r => pure r) (block w >>= fun r => pure r) := by
  simp only [bind_pure]
  exact tfq_blockW k0 w

macro "tfqw_step" plain:term:max : tactic => `(tactic| first
  | with_reducible exact tfq_throw _
  | exact tfq_blockW_pure _ _
  | exact tfq_blockW _ _
  | exact tfq_pure _ (fun _ h => WRows.sig h)
  | ((with_reducible refine tfq_get_same ?_ (fun _ _ => ?_)); · exact fun _ => rfl)
  | ((with_reducible refine tfq_tf_bind ?_ (fun _ => ?_)); · repeat' tfw_step $plain)
  | with_reducible refine tfq_ite _ ?_ ?_
  | split
  | dsimp only)

/-! ## `SIGPIPE` -/

theorem tf_getProcess : TF F S getProcess getProcess := by
  unfold LinuxUser.Syscalls.getProcess
  refine tf_get_same (fun _ => rfl) fun c _ => ?_
  split <;> first | exact tf_pure _ | exact tf_throw _

theorem tfq_getCurrent_at (k0 : KernelData) :
    TFQ (WRows k0) (fun tid k => WRows k0 k ∧ k0.current = some tid) S getCurrent getCurrent := by
  intro c held
  obtain ⟨eq,keep⟩ := tf_getCurrent (F := WRows k0) (S := S) c held
  refine ⟨eq,fun tid c' ran => ⟨keep tid c' ran,?_⟩⟩
  unfold LinuxUser.Syscalls.getCurrent at ran
  simp only [StateT.run_bind,StateT.run_get,pure_bind] at ran
  split at ran
  · rename_i found
    cases ran
    exact held.1.1 ▸ found
  · cases ran

theorem tfq_getCurrentTask_at (k0 : KernelData) (tid : Tid) :
    TFQ (fun k => WRows k0 k ∧ k0.current = some tid)
      (fun t k => (WRows k0 k ∧ k0.current = some tid) ∧ k0.task? tid = some t) S
      getCurrentTask getCurrentTask := by
  intro c held
  obtain ⟨eq,keep⟩ := tf_getCurrentTask (F := fun k => WRows k0 k ∧ k0.current = some tid) (S := S) c held
  refine ⟨eq,fun t c' ran => ⟨keep t c' ran,?_⟩⟩
  unfold LinuxUser.Syscalls.getCurrentTask at ran
  simp only [StateT.run_bind,StateT.run_get,pure_bind] at ran
  split at ran
  · rename_i found
    cases ran
    have cur : c.kernel.current = some tid := held.1.1.1.trans held.2
    simp only [KernelData.currentTask?,cur,Option.bind_some,held.1.tasks] at found
    exact found
  · cases ran

theorem tf_liftRequire {α : Type} (e : Except MissingFact α) : TF F S (liftRequire e) (liftRequire e) := by
  unfold LinuxUser.Syscalls.liftRequire
  split <;> first | exact tf_pure _ | exact tf_throw _

theorem tf_action (p : Process) (sig : Nat) : TF F S (SendSignal.action p sig) (SendSignal.action p sig) := by
  unfold SendSignal.action
  repeat' tf_step

theorem tf_ignored (k : KernelData) (pid : ProcessId) (blocked : Bool) (a : Signal.Action) (sig : Nat) :
    TF F S (SendSignal.ignored k pid blocked a sig) (SendSignal.ignored k pid blocked a sig) := by
  unfold SendSignal.ignored
  repeat' first
    | with_reducible exact tf_liftRequire _
    | (unfold LinuxUser.Recorded.require; with_reducible exact tf_liftRequire _)
    | tf_step

/-- The `__sigqueue_alloc` answer (lean-x86 `SendSignal.QueueAllocation.read`). -/
theorem tf_queueAllocation :
    TF F S LinuxUser.Syscalls.SendSignal.QueueAllocation.read LinuxUser.Syscalls.SendSignal.QueueAllocation.read := by
  unfold LinuxUser.Syscalls.SendSignal.QueueAllocation.read
  repeat' tf_step

theorem tf_queueEntry (sender : Task) (pid : ProcessId) (target : Process) (receiver : UserId) (sig : Nat)
    (code : BitVec 32) :
    TF F S (SendSignal.queueEntry sender pid target receiver sig code)
      (SendSignal.queueEntry sender pid target receiver sig code) := by
  unfold SendSignal.queueEntry
  repeat' first | with_reducible exact tf_queueAllocation | tf_step

theorem tf_prepare (tid : Tid) (task : Task) :
    TF F S (SendSignal.prepare tid task Signal.SIGPIPE Signal.SI_USER)
      (SendSignal.prepare tid task Signal.SIGPIPE Signal.SI_USER) := by
  unfold SendSignal.prepare
  have stop : (Signal.SIGPIPE != Signal.SIGSTOP) = true := by decide
  simp only [SendSignal.discardInitStop,stop,Bool.true_or,↓reduceIte,pure_bind]
  refine tf_get_same (fun _ => rfl) fun c _ => ?_
  repeat' first
    | with_reducible exact tf_getProcess
    | with_reducible exact tf_action _ _
    | with_reducible exact tf_ignored _ _ _ _ _
    | with_reducible exact tf_queueEntry _ _ _ _ _ _
    | tf_step

/-- Before the send's branch: the rows, and a queued entry is a `SIGPIPE` the caller blocks. -/
def Prepared (k0 : KernelData) (tid : Tid) (t : Task) (d : SendSignal.Delivery) (k : KernelData) : Prop :=
  ((WRows k0 k ∧ k0.current = some tid) ∧ k0.task? tid = some t) ∧
    ∀ info, d = .queued info → info.number = Signal.SIGPIPE ∧ Signal.member t.blockedSignals Signal.SIGPIPE = true

theorem tfq_prepare (k0 : KernelData) (ready : Files.DeliveryReady k0) (tid : Tid) (t : Task) :
    TFQ (fun k => (WRows k0 k ∧ k0.current = some tid) ∧ k0.task? tid = some t) (Prepared k0 tid t) S
      (SendSignal.prepare tid t Signal.SIGPIPE Signal.SI_USER) (SendSignal.prepare tid t Signal.SIGPIPE Signal.SI_USER) := by
  intro c held
  obtain ⟨eq,keep⟩ := tf_prepare (F := fun k => (WRows k0 k ∧ k0.current = some tid) ∧ k0.task? tid = some t)
    (S := S) tid t c held
  refine ⟨eq,fun d c' ran => ⟨keep d c' ran,fun info same => ?_⟩⟩
  subst same
  exact ⟨prepare_queued_number ran,
    Sub.KfChild.CalmWalk.prepare_queued_blocked (held.1.1.ready ready) (held.1.1.1.1.trans held.1.2) ran⟩

/-- What the send leaves. -/
def Sent (k0 : KernelData) : Outcome → KernelData → Prop
  | .returns _, k => Sig k0 k
  | .exits, _ => True
  | _, _ => False

theorem tfq_queue (k0 : KernelData) (tid : Tid) (t : Task) (info : Signal.Info)
    (num : info.number = Signal.SIGPIPE) (blocked : Signal.member t.blockedSignals Signal.SIGPIPE = true) :
    TFQ (fun k => (WRows k0 k ∧ k0.current = some tid) ∧ k0.task? tid = some t) (fun _ k => Sig k0 k) S
      (SendSignal.queue tid info) (SendSignal.queue tid info) := by
  intro c held
  refine ⟨(tf_modifyKernel (F := fun _ => True) (S := S) (fun _ => rfl) (fun _ _ => trivial) c trivial).1,
    fun _ c' ran => ?_⟩
  unfold SendSignal.queue LinuxUser.Syscalls.modifyKernel at ran
  simp only [StateT.run_bind,StateT.run_get,pure_bind] at ran
  cases ran
  refine ⟨held.1.1.1.1,held.1.1.1.2.2.2.1,held.1.1.1.2.2.2.2,fun tid' t' cur found => ?_⟩
  obtain rfl : tid' = tid := Option.some.inj (cur.symm.trans held.1.2)
  obtain rfl : t' = t := Option.some.inj (found.symm.trans held.2)
  refine ⟨t'.pendingSignals ++ [info],?_,?_⟩
  · rw [task?_modifyTask,if_pos rfl,held.1.1.tasks,found]
    rfl
  · unfold Task.signalPending Task.unblockedSignals
    simp only [List.filter_append,List.filter_cons,List.filter_nil,num,blocked,Bool.not_true,
      Bool.false_eq_true,↓reduceIte,List.append_nil]

/-! ### The group exit reads no socket -/

/-- A loop step with the socket table replaced in its state. -/
def stepLift (S : SocketTable) {β : Type} : ForInStep (β × KernelData) → ForInStep (β × KernelData)
  | .done b => .done (b.1,{b.2 with sockets := S})
  | .yield b => .yield (b.1,{b.2 with sockets := S})

theorem forIn_lift {α β : Type} (xs : List α) (b : β × KernelData)
    (f : α → β × KernelData → Id (ForInStep (β × KernelData)))
    (comm : ∀ a b, f a (b.1,{b.2 with sockets := S}) = stepLift S (f a b)) :
    (forIn xs (b.1,{b.2 with sockets := S}) f : Id _) =
      ((forIn xs b f : Id _).1,{(forIn xs b f : Id _).2 with sockets := S}) := by
  induction xs generalizing b with
  | nil => rfl
  | cons x xs ih =>
    rw [List.forIn_cons,List.forIn_cons,comm]
    cases f x b with
    | done b' => rfl
    | yield b' => exact ih b'

theorem retargetSignals_lift (k : KernelData) (tid : Tid) (t : Task) (mask : BitVec 64) :
    ({k with sockets := S} : KernelData).retargetSignals tid t mask = {k.retargetSignals tid t mask with sockets := S} := by
  unfold KernelData.retargetSignals
  simp only [Id.run]
  split
  · rfl
  · refine congrArg Prod.snd (forIn_lift _ (_,k) _ ?_)
    intro a b
    by_cases stop : (b.1 == 0) = true
    · simp only [ite_eq_left stop]; rfl
    · simp only [ite_eq_right stop]
      by_cases wake : (a.2.exitWork.isNone && b.1 &&& ~~~a.2.blockedSignals != 0) = true
      · simp only [ite_eq_left wake]; rfl
      · simp only [ite_eq_right wake]; rfl

theorem beginThread_lift (k : KernelData) (tid : Tid) (task : Task) (status : ExitStatus) (pf : Bool) :
    Exit.beginThread {k with sockets := S} tid task status pf = {Exit.beginThread k tid task status pf with sockets := S} := by
  unfold Exit.beginThread
  simp only [Id.run]
  split
  · rfl
  · rw [retargetSignals_lift]
    repeat' split
    all_goals first | rfl | (rename_i a b; exact absurd a b) | (rename_i a b; exact absurd b a)

theorem foldl_lift {α : Type} (f : KernelData → α → KernelData)
    (comm : ∀ K a, f {K with sockets := S} a = {f K a with sockets := S}) (xs : List α) (v : KernelData) :
    xs.foldl f {v with sockets := S} = {xs.foldl f v with sockets := S} := by
  induction xs generalizing v with
  | nil => rfl
  | cons x xs ih => rw [List.foldl_cons,List.foldl_cons,comm]; exact ih _

theorem startGroupExitMembers_lift (k : KernelData) (pid : ProcessId) (proc : Process) (st : ExitStatus)
    (members : List (Tid × Task)) :
    startGroupExitMembers {k with sockets := S} pid proc st members =
      {startGroupExitMembers k pid proc st members with sockets := S} := by
  have h := foldl_lift (S := S)
    (fun k (x : Tid × Task) => Exit.beginThread k x.1 x.2 (proc.groupExit.getD st) false)
    (fun K x => beginThread_lift ..) members
    (KernelData.modifyProcess
      {k with pendingExecs := k.pendingExecs.filter fun t _ => !(k.task? t).any (fun (member : Task) => member.process == pid)}
      pid fun p => { p with groupExit := some (proc.groupExit.getD st) })
  unfold startGroupExitMembers
  exact congrArg (fun K : KernelData => ({K with current := none} : KernelData)) h

/-- `SIGPIPE` kills the caller's group: `Exit.fatal` takes the staged branch on either table. -/
theorem tfq_fatal (k0 : KernelData) (peer : Peer k0) (tid : Tid) (t : Task) :
    TFQ (fun k => (WRows k0 k ∧ k0.current = some tid) ∧ k0.task? tid = some t) (Sent k0) S
      (SendSignal.killCaller t.process Signal.SIGPIPE) (SendSignal.killCaller t.process Signal.SIGPIPE) := by
  intro c held
  obtain ⟨other,proc,found⟩ := peer.caller tid t held.1.2 held.2
  obtain ⟨t1,row1,root1⟩ := peer.root
  have procs : c.kernel.process? t.process = some proc := by
    unfold KernelData.process? at found ⊢
    rw [held.1.1.2.1]
    exact found
  have peerLen : (c.kernel.threadsInOrder t.process).length ≠ c.kernel.tasks.size :=
    Procs.fatal_has_peer (by rw [held.1.1.tasks]; exact row1) root1 other
  have init : t.process.requireNotGlobalInit c.kernel.hostFacts.nestedPidNamespace = .ok () := by
    simp [ProcessId.requireNotGlobalInit,other]
  have run := fatal_run_with_peer (ctx := c) (.killed Signal.SIGPIPE false) procs peerLen init
  have runL := fatal_run_with_peer (ctx := lift S c) (.killed Signal.SIGPIPE false) procs peerLen init
  unfold SendSignal.killCaller
  refine ⟨?_,fun x c' ran => ?_⟩
  · rw [runL,run]
    rw [show (lift S c).kernel = {c.kernel with sockets := S} from rfl,startGroupExitMembers_lift]
    rfl
  · rw [run] at ran
    cases ran
    trivial

theorem tfq_send (k0 : KernelData) (peer : Peer k0) (tid : Tid) (t : Task) :
    TFQ (fun k => (WRows k0 k ∧ k0.current = some tid) ∧ k0.task? tid = some t) (Sent k0) S
      (Tkill.send tid t Signal.SIGPIPE Signal.SI_USER) (Tkill.send tid t Signal.SIGPIPE Signal.SI_USER) := by
  unfold Tkill.send
  refine tfq_bind (tfq_prepare k0 peer.ready tid t) fun d => ?_
  cases d with
  | dropped r => exact tfq_pure _ fun _ h => h.1.1.1.sig
  | fatal =>
    intro c held
    have found := held.1.2
    refine (tfq_bind (tfq_mono (F' := fun k => (WRows k0 k ∧ k0.current = some tid) ∧ k0.task? tid = some t)
      (Q' := fun t' k => ((WRows k0 k ∧ k0.current = some tid) ∧
        k0.task? tid = some t') ∧ t' = t) (tfq_getCurrentTask_at k0 tid) (fun _ h => h.1)
      (fun t' k h => ⟨h,Option.some.inj (h.2.symm.trans found)⟩)) fun t' => ?_) c held.1
    intro c' held'
    obtain rfl := held'.2
    exact tfq_fatal k0 peer tid t' c' held'.1
  | queued info =>
    intro c held
    obtain ⟨num,blocked⟩ := held.2 info rfl
    have step : TFQ (fun k => (WRows k0 k ∧ k0.current = some tid) ∧ k0.task? tid = some t) (Sent k0) S
        (SendSignal.queue tid info >>= fun _ => pure (Outcome.returns 0))
        (SendSignal.queue tid info >>= fun _ => pure (Outcome.returns 0)) :=
      tfq_bind (tfq_queue k0 tid t info num blocked) fun _ => tfq_pure (Outcome.returns 0) fun _ h => h
    exact step c held.1

theorem tfq_afterSend (k0 : KernelData) (plain : Plain k0) (sent : Outcome) (id : PipeId) (first : Bool)
    (written : Nat) :
    TFQ (Sent k0 sent) (WDone k0) S
      (((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.notifyAfterWrite) id first) >>= fun _ =>
        if sent matches .exits then pure Outcome.exits
        else pure (Outcome.returns ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.writeResult)
          written Errno.EPIPE)))
      (((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.notifyAfterWrite) id first) >>= fun _ =>
        if sent matches .exits then pure Outcome.exits
        else pure (Outcome.returns ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.writeResult)
          written Errno.EPIPE))) := by
  cases sent
  case returns v =>
    exact tfq_tf_bind (tf_notifyAfterWrite (Wakes.of_plain fun _ h => Sig.plain plain h) id first)
      fun _ => tfq_pure _ fun _ h => h
  case exits =>
    exact tfq_tf_bind (tf_notifyAfterWrite Wakes.any id first) fun _ => tfq_pure _ fun _ _ => trivial
  all_goals exact fun _ h => h.elim

/-! ## The write pass -/

set_option maxHeartbeats 2000000 in
theorem tfq_writePass (k0 : KernelData) (plain : Plain k0) (peer : Peer k0) (file : OpenFileId)
    (opened : OpenFile) (id : PipeId) (buffers : List UserBuffer) (count written : Nat) (first : Bool) :
    TFQ (WRows k0) (WDone k0) S
      ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.writePass) file opened id buffers count written first)
      ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.writePass) file opened id buffers count written first) := by
  rw [writePass_eq]
  refine tfq_tf_bind (tf_pipeOf _) fun pipe => ?_
  refine tfq_get_bind fun c _ => ?_
  dsimp only
  rw [show (lift S c).kernel.pipeHasReader id = c.kernel.pipeHasReader id from rfl]
  refine tfq_ite _ ?_ ?_
  · refine tfq_bind (tfq_getCurrent_at k0) fun tid => ?_
    refine tfq_bind (tfq_getCurrentTask_at k0 tid) fun t => ?_
    exact tfq_bind (tfq_send k0 peer tid t) fun sent => tfq_afterSend k0 plain sent id first written
  · repeat' tfqw_step plain

theorem tfq_pipeVectorWrite (k0 : KernelData) (plain : Plain k0) (peer : Peer k0) (file : OpenFileId)
    (opened : OpenFile) (id : PipeId) (vector : BitVec 64) (count : BitVec 32) :
    TFQ (WRows k0) (WDone k0) S (Pipe.vector file opened id vector count true)
      (Pipe.vector file opened id vector count true) := by
  unfold LinuxUser.Syscalls.Pipe.vector
  simp only [↓reduceIte]
  repeat' first
    | with_reducible exact tfq_writePass k0 plain peer _ _ _ _ _ _ _
    | tfqw_step plain

/-! ## The handler -/

/-- `writev` on a pipe end after the descriptor lookup. -/
def pipeWritevTail (file : OpenFile) (fid : OpenFileId) (p : PipeId) (vector : BitVec 64) (count : BitVec 32) :
    SysM Outcome :=
  if file.Writable then Pipe.vector fid file p vector count true
  else pure (.returns Errno.EBADF.result)

theorem checkWriteVector_pipe_bind {K : KernelData} {table : FileTable} (d : DescriptorContext K table) {p : PipeId}
    (target : d.openFile.target = .pipe p) (space : AddressSpace) (vector : BitVec 64) (count : BitVec 32)
    (g : Except (BitVec 64) (WriteAccess d) → SysM Outcome)
    (gErr : ∀ r, g (.error r) = pure (.returns r))
    (gOk : ∀ a, g (.ok a) = FileOperations.writev d space vector count a) :
    checkWriteVector "writev" d >>= g = pipeWritevTail d.openFile d.entry.openFileId p vector count := by
  rcases d with ⟨fd, entry, ⟨tgt, offset, status⟩, slot, opened⟩
  dsimp only at target
  subst target
  unfold checkWriteVector transferSupport pipeWritevTail
  by_cases w : OpenFile.Writable ⟨.pipe p, offset, status⟩
  · simp only [OpenFile.writable?, w, dite_true, ite_true, OpenTarget.properties, pure_bind, gOk]
    rfl
  · simp only [OpenFile.writable?, w, dite_false, ite_false, pure_bind, gErr]

theorem tfq_getFileTable_none_bind {β : Type} {Q : β → KernelData → Prop} {fj fs : FileTable → SysM β}
    (none : ∀ k, F k → k.currentFileTable? = none) : TFQ F Q S (getFileTable >>= fj) (getFileTable >>= fs) := by
  refine tfq_bind (Q := fun _ _ => False) (fun c held => ⟨(tf_getFileTable (F := F) c held).1,fun x c' ran => ?_⟩)
    fun _ _ h => h.elim
  unfold LinuxUser.Syscalls.getFileTable at ran
  simp only [StateT.run_bind,StateT.run_get,pure_bind,none _ held] at ran
  cases ran

theorem tfq_descriptorContext_none_bind {β : Type} {Q : β → KernelData → Prop} {kj ks : KernelData}
    {table : FileTable} {fd : Nat} (emptyJ : NoContext kj table fd) (emptyS : NoContext ks table fd)
    {fj : Option (DescriptorContext kj table) → SysM β} {fs : Option (DescriptorContext ks table) → SysM β}
    (next : TFQ F Q S (fj none) (fs none)) :
    TFQ F Q S (descriptorContext? kj table fd >>= fj) (descriptorContext? ks table fd >>= fs) := by
  intro c held
  rw [StateT.run_bind,StateT.run_bind,noContext_run emptyJ,noContext_run emptyS]
  exact next c held

theorem tfq_writevExecute (k0 : KernelData) (plain : Plain k0) (peer : Peer k0) (args : Writev.Arguments)
    (pipes : ∀ table entry file, k0.currentFileTable? = some table →
      table.descriptors.get? args.descriptor.toNat = some entry →
      k0.openFiles.openFiles.get? entry.openFileId = some file → ∃ p, file.target = .pipe p) :
    TFQ (WRows k0) (WDone k0) S (Writev.execute args) (Writev.execute args) := by
  unfold Writev.execute
  refine tfq_get_bind fun c held => ?_
  dsimp only
  cases files : k0.currentFileTable? with
  | none => exact tfq_getFileTable_none_bind fun k h => (Rows.currentFileTable h.1).trans files
  | some table =>
  refine tfq_getFileTable_bind (fun k h => (Rows.currentFileTable h.1).trans files) ?_
  refine tfq_tf_bind tf_getAddressSpace fun space => ?_
  have sameFiles : c.kernel.openFiles = k0.openFiles := held.1.2.2.2.1
  cases slot : table.descriptors.get? args.descriptor.toNat with
  | none =>
    have empty : ∀ k : KernelData, NoContext k table args.descriptor.toNat := fun _ entry found => by
      rw [slot] at found; cases found
    exact tfq_descriptorContext_none_bind (empty _) (empty _) (tfq_pure _ fun _ h => WRows.sig h)
  | some entry =>
    cases opened : k0.openFiles.openFiles.get? entry.openFileId with
    | none =>
      have empty : NoContext c.kernel table args.descriptor.toNat := fun other found => by
        rw [slot] at found; cases found; rw [sameFiles]; exact opened
      exact tfq_descriptorContext_none_bind (kj := (lift S c).kernel) empty empty
        (tfq_pure _ fun _ h => WRows.sig h)
    | some file =>
      obtain ⟨p,target⟩ := pipes table entry file files slot opened
      have openedS : c.kernel.openFiles.openFiles.get? entry.openFileId = some file := by
        rw [sameFiles]; exact opened
      refine tfq_descriptorContext_bind (kj := (lift S c).kernel) slot openedS openedS ?_
      dsimp only
      rw [checkWriteVector_pipe_bind _ target space _ _ _ (fun _ => rfl) (fun _ => rfl),
        checkWriteVector_pipe_bind _ target space _ _ _ (fun _ => rfl) (fun _ => rfl)]
      unfold pipeWritevTail
      exact tfq_ite _ (tfq_pipeVectorWrite k0 plain peer _ _ _ _ _) (tfq_pure _ fun _ h => WRows.sig h)

theorem tf_releaseUnheldSig (k0 : KernelData) (noKvm : NoKvm k0) (sp : AddressSpaceId) :
    TF (Sig k0) S (Driver.releaseUnheld sp) (Driver.releaseUnheld sp) := by
  intro c held
  have ref : c.kernel.allKvmReferenced = true :=
    NoKvm.allKvmReferenced ⟨fun id f found => noKvm.files id f (by rw [← held.2.1]; exact found),
      by rw [held.2.2.1]; exact noKvm.vms⟩
  have runS := releaseUnheld_run_of_allKvmReferenced sp c ref
  have runJ := releaseUnheld_run_of_allKvmReferenced sp (lift S c) ref
  refine ⟨?_,fun x c' ran => ?_⟩
  · show Kvm.releaseUnheld sp (lift S c) = (Kvm.releaseUnheld sp c).map (liftPair S)
    rw [runS,runJ]; rfl
  · change Kvm.releaseUnheld sp c = _ at ran
    rw [runS] at ran
    cases ran
    exact held

theorem tfq_releaseW (k0 : KernelData) (noKvm : NoKvm k0) {body : SysM Outcome}
    (h : TFQ (WRows k0) (WDone k0) S body body) :
    TFQ (WRows k0) (WDone k0) S (withDriverReleaseOnReturn body) (withDriverReleaseOnReturn body) := by
  unfold withDriverReleaseOnReturn
  refine tfq_bind h fun o => ?_
  cases o
  case returns v =>
    change TFQ (Sig k0) (WDone k0) S _ _
    repeat' first
      | exact tfq_pure _ (fun _ h => h)
      | ((refine tfq_tf_bind ?_ (fun _ => ?_)); · repeat' first | exact tf_releaseUnheldSig k0 noKvm _ | tf_step)
      | split
      | dsimp only
  case blocked =>
    change TFQ (Parked k0) (WDone k0) S _ _
    repeat' first
      | exact tfq_pure _ (fun _ h => h)
      | split
      | dsimp only
      | simp only [Bool.false_eq_true,↓reduceIte]
  case exits =>
    change TFQ (fun _ => True) (WDone k0) S _ _
    repeat' first
      | exact tfq_pure _ (fun _ h => h)
      | split
      | dsimp only
      | simp only [Bool.false_eq_true,↓reduceIte]
  all_goals exact fun _ h => False.elim h

/-- **The handler on the other socket table.** -/
theorem execute_writev (k0 : KernelData) (plain : Plain k0) (noKvm : NoKvm k0) (peer : Peer k0)
    (raw : RawArguments)
    (pipes : ∀ table entry file, k0.currentFileTable? = some table →
      table.descriptors.get? (raw.arg1.setWidth 32).toNat = some entry →
      k0.openFiles.openFiles.get? entry.openFileId = some file → ∃ p, file.target = .pipe p)
    (answers : List Answer) (cpu : CpuInfo) :
    Syscalls.execute {k0 with sockets := S} Writev.number raw answers cpu =
      (Syscalls.execute k0 Writev.number raw answers cpu).map (liftResult S) ∧
    ∀ r, Syscalls.execute k0 Writev.number raw answers cpu = .ok r → WDone k0 r.outcome r.kernel := by
  have wrap : ∀ k, Syscalls.execute k Writev.number raw answers cpu =
      runOutcome k answers (withDriverReleaseOnReturn (growingStacks (Writev.execute (Writev.Arguments.decode raw))))
        cpu := fun _ => rfl
  rw [wrap,wrap]
  exact runOutcome_lift (tfq_releaseW k0 noKvm (tfq_growingStacks
    (fun k _ _ _ _ _ held => grow_wrows held _ _ _ _ _)
    (tfq_writevExecute k0 plain peer _ pipes))) (WRows.refl k0) answers cpu

/-! ## The engine's completion -/

/-- A reply after a network step whose `writev` handler runs the same on the step's socket
table is accepted on the source side. -/
theorem writev_reply {h s u tid t e answers next events} (src : SourceFacts h s)
    (before : StartupCall.Pending s tid t e) (after : StartupCall.Pending u tid t e)
    (number : e.context.get .rax &&& 0xffffffff = Writev.number)
    (ext : u.external = {s.external with sockets := u.external.sockets})
    (lifted : Syscalls.execute u.external Writev.number (Engine.syscallArguments e.context) answers (Engine.cpuInfo P) =
      (Syscalls.execute s.external Writev.number (Engine.syscallArguments e.context) answers (Engine.cpuInfo P)).map
        (liftResult u.external.sockets))
    (done : ∀ r, Syscalls.execute s.external Writev.number (Engine.syscallArguments e.context) answers
      (Engine.cpuInfo P) = .ok r → WDone s.external r.outcome r.kernel)
    (reply : Engine.step P u (.reply answers) = .next next events) :
    ∃ old es, Engine.step P s (.reply answers) = .next old es := by
  let entryU : PendingEntry u tid t e := ⟨after.current,after.found,after.phase,after.filters⟩
  obtain ⟨r,raw,_⟩ := entryU.accepted reply
  rw [number,lifted] at raw
  cases ran : Syscalls.execute s.external Writev.number (Engine.syscallArguments e.context) answers (Engine.cpuInfo P) with
  | error stop => rw [ran] at raw; cases raw
  | ok rs =>
    have post := done rs ran
    rcases rs with ⟨o,K,ev⟩
    have areas := Quiet.areasKept_of_source src.machine.childCalls.rseq K
    have runU : Syscalls.execute u.external (e.context.get .rax &&& 0xffffffff) (Engine.syscallArguments e.context)
        answers (Engine.cpuInfo P) = .ok ⟨o,{K with sockets := u.external.sockets},ev⟩ := by
      rw [number,lifted,ran]; rfl
    cases o
    case returns v =>
      have normal := accepted_return_normal entryU runU reply
      obtain ⟨cur,_,_,rows⟩ := post
      obtain ⟨ps,found,pending⟩ := rows tid t before.current before.found
      exact ⟨_,_,engine_reply_returns _ _ _ {t with pendingSignals := ps} _ _ _ _ _ before.current before.found
        before.phase before.filters (by rw [number]; exact ran) rfl normal (cur.trans before.current) found
        before.phase (pending.trans before.quiet) before.refresh areas⟩
    case blocked =>
      obtain ⟨current,_,_,tid',t',en,w,selected,row,_,parked⟩ := post
      have same : tid' = tid := Option.some.inj (selected.symm.trans before.current)
      subst same
      have eqt : t' = t := Option.some.inj (row.symm.trans before.found)
      subst eqt
      exact engine_reply_blocked before.current before.found before.phase before.filters
        (by rw [number]; exact ran) rfl (current.trans before.current) parked areas
    case exits =>
      have areasU : Rseq.areasKept u.external {K with sockets := u.external.sockets} = true := by
        rw [ext]; exact areas
      obtain ⟨refU,pendingU,foundU,entryU'⟩ := pendingSyscall?_of after.current after.found after.phase
      simp only [Engine.step,after.current,Option.isNone_some,Bool.false_and,Bool.false_eq_true,ite_false,
        pendingU,Engine.replySyscall,Engine.seccompVerdict,foundU,after.filters,entryU',syscallNumber_eq,runU,
        Engine.completeSyscall,Rseq.guardTransition,areasU,↓reduceIte] at reply
      obtain ⟨ref,pending,found,entry⟩ := pendingSyscall?_of before.current before.found before.phase
      simp only [Engine.step,before.current,Option.isNone_some,Bool.false_and,Bool.false_eq_true,ite_false,
        pending,Engine.replySyscall,Engine.seccompVerdict,found,before.filters,entry,syscallNumber_eq,
        number ▸ ran,Engine.completeSyscall,Rseq.guardTransition,areas,↓reduceIte]
      split at reply
      · cases reply
      · rename_i kept
        split
        · rename_i bad
          exact absurd bad kept
        · exact ⟨_,_,rfl⟩
    all_goals exact post.elim

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.NetworkWritevRun
