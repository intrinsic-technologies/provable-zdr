import ProvableZdr.Gate.Proof.Sub.IoRetry.Body
import ProvableZdr.Gate.Proof.Files.WriteBufferChecks

/-! # Retried transfers: the own-space error walk

`ChildExecPath.ParentAction` with the address space a parameter. `Own sp S op`: every successful run
of `op` keeps the kernel property `S`, and a `.grewStack` error of `op` from a kernel in `S` names
the space `sp`. `OwnState sp` is the property of the retry body of a task whose space is `sp`: the
current task, when there is one, runs in `sp`; the kernel is ready for signal delivery and holds
only VSOCK sockets. The pipe and VSOCK transfer bodies keep it. -/

namespace ProvableZdr.Gate.Proof.Sub.IoRetry.GrewWalk
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls KernelFrame

structure Own (sp : AddressSpaceId) (S : KernelData → Prop) {α : Type} (op : SysM α) : Prop where
  ok : Files.WriteActions.KernelKeeps S op
  grew : ∀ {c : Context} {sid start count rem}, S c.kernel →
    op.run c = .error (.input (.grewStack sid start count rem)) → sid = sp.val

namespace Own
variable {sp : AddressSpaceId} {S : KernelData → Prop}

theorem of_noGrowth {α : Type} {op : SysM α} (keep : Files.WriteActions.KernelKeeps S op)
    (quiet : Files.NoGrowth op) : Own sp S op :=
  ⟨keep, fun _ fail => (quiet _ _ _ _ _ fail).elim⟩

theorem ret {α : Type} (v : α) : Own sp S (pure v) :=
  of_noGrowth (Files.WriteActions.KernelKeeps.ret _) (Files.NoGrowth.pure _)

theorem stop {α : Type} (err : Stop) (never : ∀ i a n r, err ≠ .input (.grewStack i a n r)) :
    Own sp S (throw err : SysM α) :=
  of_noGrowth (Files.WriteActions.KernelKeeps.stop _)
    (fun _ i a n r eq => never i a n r (Except.error.inj eq))

theorem gap {α : Type} (message : String) : Own sp S (throw (.gap message) : SysM α) :=
  of_noGrowth (Files.WriteActions.KernelKeeps.stop _) (Files.NoGrowth.gap message)

theorem invalid {α : Type} : Own sp S (throw (.input .invalid) : SysM α) :=
  of_noGrowth (Files.WriteActions.KernelKeeps.stop _) Files.NoGrowth.invalid

theorem invariant (reason : String) {α : Type} : Own sp S (throw (.invariant reason) : SysM α) :=
  of_noGrowth (Files.WriteActions.KernelKeeps.stop _) (Files.NoGrowth.invariant reason)

theorem bind {α β : Type} {op : SysM α} {f : α → SysM β}
    (first : Own sp S op) (rest : ∀ x, Own sp S (f x)) : Own sp S (op >>= f) := by
  refine ⟨Files.WriteActions.KernelKeeps.seq first.ok (fun x => (rest x).ok), ?_⟩
  intro c i a n r h fail
  rcases KWalk.run_bind_error fail with bad | ⟨x, mid, ran, bad⟩
  · exact first.grew h bad
  · exact (rest x).grew (first.ok h ran) bad

theorem branch {α : Type} (p : Prop) [Decidable p] (l r : SysM α)
    (yes : Own sp S l) (no : Own sp S r) : Own sp S (if p then l else r) := by
  split <;> assumption

theorem inspect {α : Type} (f : Context → SysM α) (tail : ∀ c, S c.kernel → Own sp S (f c)) :
    Own sp S (get >>= f) := by
  constructor
  · intro c d v h ran
    exact (tail c h).ok h (Transfers.run_get_bind ran)
  · intro c i a n r h fail
    exact (tail c h).grew h (by simpa only [StateT.run_bind, StateT.run_get, pure_bind] using fail)

theorem getState : Own sp S (get : SysM Context) :=
  of_noGrowth Files.WriteActions.KernelKeeps.getState Files.NoGrowth.get

theorem answer : Own sp S readAnswer :=
  of_noGrowth Files.WriteActions.KernelKeeps.answer Files.NoGrowth.answer

theorem succeeds (err : Errno) : Own sp S (readSucceedsOr err) := by
  unfold readSucceedsOr
  refine bind answer (fun a => ?_)
  cases a.succeedsOr? err <;> first | apply ret | exact stop _ (fun _ _ _ _ => nofun)

theorem put {k : KernelData} (held : S k) : Own sp S (setKernel k) :=
  of_noGrowth (by rintro _ _ _ _ ⟨⟩; exact held) (by rintro _ _ _ _ _ ⟨⟩)

theorem requires {α : Type} (fact : Recorded α) (ref : MissingFact) : Own sp S (fact.require ref) :=
  of_noGrowth (Files.WriteActions.KernelKeeps.required fact ref)
    ((privconst% ProvableZdr.Gate.Proof.Files.WriteBufferChecks
      ProvableZdr.Gate.Proof.Files.WriteBufferChecks.system_fact) fact ref)

theorem changed (edit : KernelData → KernelData) (keep : ∀ k, S k → S (edit k)) :
    Own sp S (modifyKernel edit) :=
  of_noGrowth (by rintro c _ _ h ⟨⟩; exact keep c.kernel h) (by rintro _ _ _ _ _ ⟨⟩)

private theorem stack (task : Task) (own : task.space = sp) (kind : AddressSpace.Access) (addr n : Nat) :
    Own sp S ((privconst% LinuxUser.Syscalls.Monad LinuxUser.Syscalls.checkStackGrowthFor) task kind addr n) := by
  have report (a n r : Nat) : Own sp S (throw (.input (.grewStack task.space.val a n r)) : SysM Unit) := by
    refine ⟨Files.WriteActions.KernelKeeps.stop _, ?_⟩
    intro c id st ct rem held fail
    cases fail
    exact congrArg AddressSpaceId.val own
  have remember (list : List (AddressSpaceId × Nat)) : Own sp S
      (modify fun c : Context => {c with failedGrowths := some list}) := by
    refine of_noGrowth ?_ (by rintro _ _ _ _ _ ⟨⟩)
    rintro c _ _ held ⟨⟩
    exact held
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Monad `LinuxUser.Syscalls.checkStackGrowthFor))))
  repeat' first
    | with_reducible apply succeeds
    | with_reducible apply getState
    | with_reducible apply ret
    | with_reducible apply report
    | with_reducible apply remember
    | with_reducible apply gap
    | (with_reducible refine bind ?_ (fun _ => ?_))
    | (try dsimp only) <;> split

private theorem accessFor (t : Task) (own : t.space = sp) (kind : AddressSpace.Access) (addr n : Nat) :
    Own sp S (checkUserAccessFor t kind addr n) := by
  unfold checkUserAccessFor
  refine bind getState (fun c => ?_)
  split
  · exact stop _ (fun _ _ _ _ => nofun)
  · exact stack t own kind addr n

theorem access (actor : ∀ {k}, S k → ∀ t, k.currentTask? = some t → t.space = sp)
    (kind : AddressSpace.Access) (addr n : Nat) : Own sp S (checkUserAccess kind addr n) := by
  unfold checkUserAccess
  refine inspect _ (fun c h => ?_)
  cases found : c.kernel.currentTask? with
  | none => exact ret ()
  | some t => exact accessFor t (actor h t found) kind addr n

theorem listLoop {α β : Type} (xs : List α) (b : β) (f : α → β → SysM (ForInStep β))
    (each : ∀ x v, Own sp S (f x v)) : Own sp S (forIn xs b f) := by
  induction xs generalizing b with
  | nil => exact ret b
  | cons x xs ih =>
    rw [List.forIn_cons]
    apply bind (each x b)
    rintro (_ | _) <;> first | apply ret | apply ih

theorem rangeLoop {β : Type} (xs : Std.Legacy.Range) (b : β) (f : Nat → β → SysM (ForInStep β))
    (each : ∀ x v, Own sp S (f x v)) : Own sp S (forIn xs b f) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']; exact listLoop _ b f each

theorem ignoredResult {α : Type} {op : SysM α} (h : Own sp S op) : Own sp S (discard op) :=
  bind h (fun _ => ret PUnit.unit)

end Own

/-- Lift exact task and table lookups, pure results and call-error branches. -/
macro "own_packet" : tactic => `(tactic| (try dsimp only) <;> first
  | with_reducible apply Own.getState
  | with_reducible apply Own.answer
  | with_reducible apply Own.succeeds
  | with_reducible apply Own.requires
  | with_reducible apply Own.ret
  | with_reducible apply Own.invalid
  | with_reducible apply Own.gap
  | with_reducible apply Own.invariant
  | with_reducible refine Own.bind ?_ (fun _ => ?_)
  | split)

namespace Own
variable {sp : AddressSpaceId} {S : KernelData → Prop}

theorem space : Own sp S getAddressSpace := by
  unfold getAddressSpace Stop.currentSpaceMissing; repeat' own_packet
theorem task : Own sp S getCurrentTask := by unfold getCurrentTask; repeat' own_packet
theorem curr : Own sp S getCurrent := by unfold getCurrent; repeat' own_packet
theorem process : Own sp S getProcess := by unfold getProcess; repeat' own_packet

theorem changeTask (f : Task → Task)
    (keep : ∀ {k i t}, S k → k.task? i = some t → S (k.setTask i (f t))) :
    Own sp S (modifyCurrentTask f) := by
  constructor
  · intro c last v h ran
    obtain ⟨i, t, _, found, eq⟩ := run_modifyCurrentTask ran
    exact eq ▸ keep h found
  · have safe : Own sp (fun _ => True) (modifyCurrentTask f) := by
      unfold modifyCurrentTask
      exact bind curr (fun i => bind task (fun t =>
        changed (fun k => k.setTask i (f t)) (fun _ _ => trivial)))
    intro c id st n rem _ failure
    exact safe.grew trivial failure

theorem outcomeErrors (errors : List Errno) : Own sp S (readErrorAnswer? errors) := by
  unfold readErrorAnswer?
  repeat' first | (apply stop; intro _ _ _ _; nofun) | own_packet

end Own

macro "own_buffer" : tactic => `(tactic| first
  | with_reducible apply Own.task
  | with_reducible apply Own.curr
  | with_reducible apply Own.space
  | with_reducible apply Own.outcomeErrors
  | with_reducible apply Own.ignoredResult Own.answer
  | with_reducible refine Own.listLoop _ _ _ (fun _ _ => ?_)
  | with_reducible refine Own.rangeLoop _ _ _ (fun _ _ => ?_)
  | own_packet)

/-! ## The state of a retry body -/

/-- During the retry body of a task whose space is `sp`: the current task, if any, runs in `sp`;
the kernel is ready for signal delivery and holds only VSOCK sockets. -/
structure OwnState (sp : AddressSpaceId) (k : KernelData) : Prop where
  caller : ∀ t, k.currentTask? = some t → t.space = sp
  ready : Files.DeliveryReady k
  sockets : OnlyVsockSockets k

namespace OwnState
variable {sp : AddressSpaceId}

theorem tables {k u : KernelData} (h : OwnState sp k)
    (tasks : u.tasks = k.tasks := by rfl) (sel : u.current = k.current := by rfl)
    (ready : Files.DeliveryReady u := by exact ⟨h.ready.root, h.ready.init, h.ready.actions⟩)
    (sock : OnlyVsockSockets u := by exact h.sockets) : OwnState sp u := by
  refine ⟨?_, ready, sock⟩
  intro t found
  have same : u.task? = k.task? := funext fun _ => by simp only [KernelData.task?, tasks]
  exact h.caller _ (by simpa only [KernelData.currentTask?, sel, same] using found)

theorem of_frame {k u : KernelData} (h : OwnState sp k) (frame : Procs.MemoryFrame k u) :
    OwnState sp u := by
  cases frame
  exact ⟨h.caller, ⟨h.ready.root, h.ready.init, h.ready.actions⟩, h.sockets⟩

theorem copy {k u : KernelData} {addr bytes} (h : OwnState sp k)
    (written : k.copyToUser addr bytes = some u) : OwnState sp u :=
  h.of_frame (.copy written)

theorem setTask {k : KernelData} {i t} (h : OwnState sp k) (found : k.task? i = some t)
    (v : Task) (space : t.space = v.space := by rfl) (group : t.process = v.process := by rfl) :
    OwnState sp (k.setTask i v) := by
  refine ⟨?_, ⟨h.ready.root, ?_, h.ready.actions⟩, h.sockets⟩
  · intro actor active
    obtain ⟨tid, sel, row⟩ := Option.bind_eq_some_iff.mp active
    rw [task?_setTask] at row
    split at row
    · rename_i here
      subst tid
      cases row
      exact space ▸ h.caller _ (by simpa only [KernelData.currentTask?, show k.current = some i from sel,
        Option.bind_some] using found)
    · exact h.caller _ (by simpa only [KernelData.currentTask?, show k.current = some tid from sel,
        Option.bind_some] using row)
  · rw [task?_setTask]
    split
    · rename_i here
      subst i
      simpa only [found, Option.map_some, group] using h.ready.init
    · exact h.ready.init

/-! ## User memory -/

local notation "Acts" => Own sp (OwnState sp)

theorem access (kind : AddressSpace.Access) (addr n : Nat) : Acts (checkUserAccess kind addr n) :=
  Own.access (fun h => h.caller) kind addr n

theorem read (addr : BitVec 64) (n : Nat) : Acts (readUserBytes addr n) := by
  unfold readUserBytes
  repeat' first | with_reducible apply access | with_reducible apply Own.space | own_packet

/-- The copy primitive (lean-x86), the body `counted` compares with `.completed`. -/
theorem ended (addr : BitVec 64) (bytes : List UInt8) (count : Nat) (full : Bool) :
    Acts (writeUserBytesEnd addr bytes count full) := by
  have short (n m) : Acts (checkShortCopyFault n m) := by unfold checkShortCopyFault; repeat' own_packet
  unfold writeUserBytesEnd
  repeat' first
    | (apply Own.put; exact OwnState.copy (by assumption) (by assumption))
    | with_reducible apply short
    | with_reducible apply access
    | with_reducible apply Own.space
    | (with_reducible apply Own.inspect; intro c old)
    | own_packet

theorem scatterCount (bs : List UserBuffer) (bytes : List UInt8) (count : Nat) :
    Acts (LinuxUser.Syscalls.Files.scatterWithCount bs bytes count) := by
  unfold LinuxUser.Syscalls.Files.scatterWithCount
  repeat' first | with_reducible apply ended | own_buffer

theorem readBuffers (bs : List UserBuffer) (n : Nat) (fault : Option Nat) :
    Acts (LinuxUser.Syscalls.Files.readBuffers bs n fault) := by
  unfold LinuxUser.Syscalls.Files.readBuffers
  repeat' first | with_reducible apply access | own_buffer

/-- A blocking body saves just the issuing task's entry. -/
theorem block (reason : Wait) : Acts (Syscalls.block reason) := by
  have entry : Acts getSyscallEntry := by
    unfold getSyscallEntry
    repeat' first | with_reducible apply Own.task | own_packet
  unfold Syscalls.block
  refine Own.bind entry (fun e => ?_)
  refine Own.bind (Own.changeTask _ ?_) (fun _ => Own.ret _)
  exact fun h found => h.setTask found _

/-! ## `SIGPIPE` -/

/-- A ready kernel running a default-fatal signal either rejects the death of global init or
starts the exit work of a different group alongside init, leaving no task current. -/
private theorem fatal (pid : ProcessId) (st : ExitStatus) : Acts (Exit.fatal pid st) := by
  have classify (c : Context) (h : OwnState sp c.kernel) :
      (∃ err, (Exit.fatal pid st).run c = .error err ∧ ∀ i a n r, err ≠ .input (.grewStack i a n r)) ∨
      ∃ proc, c.kernel.process? pid = some proc ∧ pid ≠ .namespaceInit ∧
          (Exit.fatal pid st).run c = .ok (.exits,
            {c with kernel := VM.startGroupExitMembers c.kernel pid proc st (c.kernel.threadsInOrder pid)}) := by
    by_cases same : pid = .namespaceInit
    · subst pid
      left
      unfold Exit.fatal
      simp only [StateT.run_bind, StateT.run_get, pure_bind, Files.check_init_exit_eq, h.ready.root]
      exact ⟨_, rfl, fun _ _ _ _ => nofun⟩
    have permitted : pid.requireNotGlobalInit c.kernel.hostFacts.nestedPidNamespace = .ok () := by
      simp [ProcessId.requireNotGlobalInit, same]
    cases row : c.kernel.process? pid with
    | none =>
      left
      unfold Exit.fatal
      simp only [StateT.run_bind, StateT.run_get, pure_bind, Files.check_init_exit_eq, permitted, liftRequire,
        StateT.run_pure, Files.commit_group_eq, row]
      exact ⟨_, rfl, fun _ _ _ _ => nofun⟩
    | some proc =>
      obtain ⟨init, hit, group⟩ := Option.map_eq_some_iff.mp h.ready.init
      exact .inr ⟨proc, rfl, same, fatal_run_with_peer _ row (Procs.fatal_has_peer hit group same) permitted⟩
  constructor
  · intro c d out h ran
    have ready := (Handled.fatal h.ready ran).1.ready h.ready
    obtain ⟨init, hit, group⟩ := Option.map_eq_some_iff.mp h.ready.init
    rcases classify c h with ⟨_, bad, _⟩ | ⟨proc, _, other, ok⟩
    · rw [bad] at ran; contradiction
    have fs := Files.fatal_with_init h.ready.root ⟨init, hit, group⟩ ran
    have sock : OnlyVsockSockets d.kernel := fun id sk row => h.sockets id sk (by
      simpa only [KernelData.socket?, fs.sockets] using row)
    rw [ok] at ran; cases ran
    refine ⟨?_, ready, sock⟩
    intro t current; cases current
  · intro c i a n r h ran
    rcases classify c h with ⟨err, bad, never⟩ | ⟨_, _, _, ok⟩
    · rw [bad] at ran; exact (never _ _ _ _ (Except.error.inj ran)).elim
    · rw [ok] at ran; contradiction

private theorem prepare (target : Tid) (t : Task) :
    Acts (SendSignal.prepare target t Signal.SIGPIPE Signal.SI_USER) := by
  have discard_ (p : ProcessId) : Acts (SendSignal.discardInitStop p Signal.SIGPIPE) :=
    Own.ret false
  have act (g : Process) : Acts (SendSignal.action g Signal.SIGPIPE) := by
    unfold SendSignal.action; repeat' own_packet
  have ignored (k p b a) : Acts (SendSignal.ignored k p b a Signal.SIGPIPE) := by
    unfold SendSignal.ignored; repeat' own_packet
  -- lean-x86: the queue allocation answer is `SendSignal.QueueAllocation.read`.
  have alloc : Acts SendSignal.QueueAllocation.read := by
    unfold SendSignal.QueueAllocation.read readSucceedsOr; repeat' own_packet
  have info (t p proc user) : Acts (SendSignal.queueEntry t p proc user Signal.SIGPIPE Signal.SI_USER) := by
    unfold SendSignal.queueEntry
    repeat' first | with_reducible exact alloc | own_packet
  unfold SendSignal.prepare
  repeat' first | with_reducible apply discard_ | with_reducible apply act | with_reducible apply ignored
                | with_reducible apply info | with_reducible apply Own.task
                | with_reducible apply Own.process | own_packet

private theorem enqueue (tid : Tid) (info : Signal.Info) : Acts (SendSignal.queue tid info) := by
  apply Own.changed
  intro k h
  refine ⟨?_, ⟨h.ready.root, ?_, h.ready.actions⟩, h.sockets⟩
  · intro t active
    obtain ⟨i, sel, row⟩ := Option.bind_eq_some_iff.mp active
    rw [task?_modifyTask] at row
    split at row
    · rename_i same
      subst same
      obtain ⟨old, was, rfl⟩ := Option.map_eq_some_iff.mp row
      exact h.caller old (by simp only [KernelData.currentTask?, show k.current = some _ from sel,
        Option.bind_some, was])
    · exact h.caller t (by simp only [KernelData.currentTask?, show k.current = some _ from sel,
        Option.bind_some, row])
  · rw [task?_modifyTask]
    split
    · rename_i eq; subst tid
      obtain ⟨init, row, group⟩ := Option.map_eq_some_iff.mp h.ready.init
      simp [row, group]
    · exact h.ready.init

theorem pipeSignal (target : Tid) (receiver : Task) :
    Acts (Tkill.send target receiver Signal.SIGPIPE Signal.SI_USER) := by
  unfold Tkill.send SendSignal.killCaller
  with_reducible refine Own.bind (prepare target receiver) (fun d => ?_)
  cases d <;> repeat' first | with_reducible apply enqueue | with_reducible apply fatal
                            | with_reducible apply Own.task | own_packet

/-! ## Pipes -/

section Pipes
open LinuxUser.Syscalls.Pipe

private theorem getPipe (file : OpenFileId) : Acts
    ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.getPipe) file) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.getPipe))))
  repeat' first | (apply Own.stop; intro _ _ _ _; nofun) | own_packet

private theorem pipeOf (id : PipeId) : Acts
    ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.pipeOf) id) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.pipeOf))))
  repeat' own_packet

private theorem setPipe (id : PipeId) (p : LinuxUser.Pipe) : Acts
    ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.setPipe) id p) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.setPipe))))
  apply Own.changed
  intro _ h
  exact h.tables

private theorem notifyReaders (id : PipeId) : Acts
    ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.notifyReaders) id) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.notifyReaders))))
  apply Own.changed
  intro _ h
  exact h.tables

private theorem notifyWriters (id : PipeId) : Acts
    ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.notifyWriters) id) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.notifyWriters))))
  apply Own.changed
  intro _ h
  exact h.tables

private theorem notifyAfterWrite (id : PipeId) (first : Bool) : Acts
    ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.notifyAfterWrite) id first) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.notifyAfterWrite))))
  repeat' first | with_reducible apply notifyReaders | with_reducible apply notifyWriters | own_packet


/-- The pipe passes (lean-x86): the reply's count, its bound, a discarded copy,
and the write pass's failure choice. -/
private theorem pipeCount : Acts readCount := by unfold readCount; repeat' own_buffer

private theorem pipeDrop {α : Type} {op : SysM α} (keeps : Acts op) : Acts (discard op) := by
  show Acts (op >>= fun _ => pure PUnit.unit); repeat' first | exact keeps | own_buffer

private theorem pipeOfCount (available n : Nat) : Acts (LinuxUser.Syscalls.Pipe.ReadChoice.ofCount available n) := by
  unfold LinuxUser.Syscalls.Pipe.ReadChoice.ofCount; repeat' own_buffer

private theorem pipePeek (n : Nat) : Acts (peekAnswers n) := by unfold peekAnswers; repeat' own_buffer

private theorem pipeWriteChoice (chunks : Nat) : Acts (LinuxUser.Syscalls.Pipe.WriteChoice.read chunks) := by
  unfold LinuxUser.Syscalls.Pipe.WriteChoice.read
  repeat' first | with_reducible exact pipePeek _ | with_reducible apply pipeDrop | own_buffer

private theorem pipeReadPass (f : OpenFileId) (opened : OpenFile) (id : PipeId) (bs : List UserBuffer)
    (n : Nat) (first : Bool) : Acts
    ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.readPass) f opened id bs n first) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.readPass))))
  repeat' first | with_reducible exact pipeCount | with_reducible apply pipeOfCount | with_reducible apply pipeWriteChoice | with_reducible apply pipeDrop | with_reducible apply pipeOf | with_reducible apply block | with_reducible apply scatterCount
                | with_reducible apply setPipe | with_reducible apply notifyReaders
                | with_reducible apply notifyWriters | with_reducible apply Own.branch
                | (apply Own.stop; intro _ _ _ _; nofun) | own_buffer

set_option maxHeartbeats 1600000 in
private theorem pipeWritePass (f : OpenFileId) (opened : OpenFile) (id : PipeId) (bs : List UserBuffer)
    (n written : Nat) (first : Bool) : Acts
    ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.writePass) f opened id bs n written first) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.writePass))))
  repeat' first | with_reducible exact pipeCount | with_reducible apply pipeOfCount | with_reducible apply pipeWriteChoice | with_reducible apply pipeDrop | with_reducible apply pipeOf | with_reducible apply block | with_reducible apply readBuffers
                | with_reducible apply pipeSignal | with_reducible apply setPipe
                | with_reducible apply notifyReaders | with_reducible apply notifyAfterWrite
                | with_reducible apply Own.branch
                | (apply Own.stop; intro _ _ _ _; nofun) | own_buffer

theorem pipeResumeRead (f : OpenFileId) (bs : List UserBuffer) (n : Nat) : Acts (Pipe.resumeRead f bs n) := by
  unfold Pipe.resumeRead
  repeat' first | with_reducible apply getPipe | with_reducible apply pipeReadPass | own_buffer

theorem pipeResumeWrite (f : OpenFileId) (bs : List UserBuffer) (n written : Nat) :
    Acts (Pipe.resumeWrite f bs n written) := by
  unfold Pipe.resumeWrite
  repeat' first | with_reducible apply getPipe | with_reducible apply pipeWritePass | own_buffer

theorem pipeInterruptRead (f : OpenFileId) : Acts (Pipe.interruptRead f) := by
  unfold Pipe.interruptRead
  repeat' first | with_reducible apply getPipe | with_reducible apply pipeOf | own_buffer

theorem pipeInterruptWrite (f : OpenFileId) (n : Nat) : Acts (Pipe.interruptWrite f n) := by
  unfold Pipe.interruptWrite
  repeat' first | with_reducible apply getPipe | with_reducible apply pipeOf
                | with_reducible apply notifyAfterWrite | own_buffer

end Pipes

/-! ## VSOCK transfers -/

section Vsock
open LinuxUser.Syscalls.Socket

theorem socketHeld (f : OpenFileId) :
    Acts ((privconst% LinuxUser.Syscalls.Socket.Vsock LinuxUser.Syscalls.Socket.Vsock.held) f) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Socket.Vsock `LinuxUser.Syscalls.Socket.Vsock.held))))
  unfold heldSocket
  repeat' first | (apply Own.stop; intro _ _ _ _; nofun) | own_packet

theorem setVsock (id : SocketId) (st : LinuxUser.Socket.VsockState) :
    Acts ((privconst% LinuxUser.Syscalls.Socket.Vsock LinuxUser.Syscalls.Socket.Vsock.setState) id st) := by
  refine Own.of_noGrowth ?_ (by rintro _ _ _ _ _ ⟨⟩)
  intro c last v h ran
  have sock := Files.PreservesProtocols.setState id st h.sockets ran
  cases ran
  exact h.tables (sock := sock)

private theorem waitSocket (it : SocketTransfer) (wait : VsockWait) :
    Acts ((privconst% LinuxUser.Syscalls.Socket.Vsock LinuxUser.Syscalls.Socket.Vsock.waitFor) it wait) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Socket.Vsock `LinuxUser.Syscalls.Socket.Vsock.waitFor))))
  repeat' first | with_reducible apply block | own_buffer

theorem emitSocket (id : SocketId) (out : LinuxUser.Socket.NetworkOutput) : Acts (Network.emit id out) :=
  Own.of_noGrowth (by rintro _ _ _ h ⟨⟩; exact h) (by rintro _ _ _ _ _ ⟨⟩)

theorem socketReceive (it : SocketTransfer) (resuming : Bool) : Acts (Vsock.receive it resuming) := by
  have count : Acts readCount := by unfold readCount; repeat' own_buffer
  unfold Vsock.receive
  repeat' first | with_reducible apply socketHeld | with_reducible apply waitSocket
                | with_reducible apply setVsock | with_reducible exact count
                | with_reducible apply scatterCount
                | (apply Own.stop; intro _ _ _ _; nofun) | own_buffer

private theorem broken (n : Nat) (flags : BitVec 32) : Acts (Stream.brokenPipe n flags) := by
  unfold Stream.brokenPipe
  repeat' first | with_reducible apply pipeSignal | own_buffer

theorem socketSend (it : SocketTransfer) : Acts (Vsock.send it) := by
  have peek (m) : Acts (peekAnswers m) := by unfold peekAnswers; repeat' own_buffer
  have gather (bs n) : Acts (Message.gather bs n) := by
    unfold Message.gather
    repeat' first | with_reducible apply readBuffers | with_reducible exact peek _
                  | with_reducible apply Own.ignoredResult | own_buffer
  unfold Vsock.send
  repeat' first | with_reducible apply socketHeld | with_reducible apply waitSocket | with_reducible apply setVsock
                | with_reducible apply broken | with_reducible apply gather
                | with_reducible apply emitSocket | own_buffer

theorem socketResumeTransfer (it : SocketTransfer) (sending intr : Bool) :
    Acts (Vsock.resumeTransfer it sending intr) := by
  unfold Vsock.resumeTransfer
  repeat' first | with_reducible apply socketHeld | with_reducible apply socketSend
                | with_reducible apply socketReceive | own_buffer

end Vsock

end OwnState

end ProvableZdr.Gate.Proof.Sub.IoRetry.GrewWalk
