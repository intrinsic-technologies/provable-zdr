import ProvableZdr.Gate.Proof.Machine.KernelFrame.Pending
import ProvableZdr.Gate.Proof.Machine.KernelFrame.PeerStore
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Storage
import ProvableZdr.Gate.Proof.Machine.KernelFrame.DescriptorRetryRows
import ProvableZdr.Gate.Proof.CrossTaskRetryGrowth
import ProvableZdr.Gate.Proof.CrossTaskMachinePeerPages
import ProvableZdr.Gate.Proof.Machine.Pid1Init
import ProvableZdr.Gate.Proof.Machine.ProcessResume

/-! Preservation of peer pages through the blocked waits admitted by the gate.
The successful handler may copy data to userspace, stage SIGPIPE or reap a child.
The retry also restores the scheduler selection and releases the wait's file descriptions. -/

namespace ProvableZdr.Gate.Proof.Fields.PeerPages
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs

namespace Retry
open LinuxUser.Syscalls Walk LinuxUser.Syscalls.Socket
open Files.WriteActions.KernelKeeps

open KernelFrame

private abbrev Resources (k : KernelData) :=
  peerPages k ∧ Files.DeliveryReady k ∧ VM.NoKvm k ∧ OnlyVsockSockets k

/-- The handler can use the CPU for the retried Walk.task and can relinquish it on fatal exit. -/
private structure BodyState (actor : Tid) (origin k : KernelData) : Prop where
  pages : peerPages k
  ready : Files.DeliveryReady k
  free : VM.NoKvm k
  sockets : OnlyVsockSockets k
  rows : DescriptorRetryRows actor origin k
  selected : ∀ i, k.current = some i → i = actor
  reads : actor ≠ pid1 → ParentReads origin k
  pending : actor ≠ pid1 → pid1Entry k = pid1Entry origin

section
variable {actor : Tid} {origin : KernelData}
local notation "State" => BodyState actor origin
local notation "Keeps" => Files.WriteActions.KernelKeeps (BodyState actor origin)

private theorem read {α : Type} {act : SysM α} (r : Reads act) : Keeps act :=
  fun h ran => r ran ▸ h

private theorem tables {k u : KernelData} (h : State k)
    (tasks : u.tasks = k.tasks := by rfl) (spaces : u.spaces = k.spaces := by rfl)
    (fs : u.fileSystem = k.fileSystem := by rfl) (backing : u.backing = k.backing := by rfl)
    (fileTables : u.fileTables = k.fileTables := by rfl) (selected : u.current = k.current := by rfl)
    (entries : EntriesKept k u := by
      first
      | exact EntriesKept.same rfl rfl
      | refine EntriesKept.of_tables ?_ ?_
        · rfl
        intro id opened
        first
        | exact (EntriesKept.mapEpolls _ _ id).trans opened
        | exact (EntriesKept.mapEpolls _ _ id).trans ((EntriesKept.mapEpolls _ _ id).trans opened))
    (ready : Files.DeliveryReady u := by exact ⟨h.ready.root,h.ready.init,h.ready.actions⟩)
    (free : VM.NoKvm u := by first | exact ⟨h.free.files,h.free.vms⟩ | exact VM.noKvm_mapEpolls h.free _)
    (sock : OnlyVsockSockets u := by exact h.sockets) : State u :=
  ⟨peerPages_of_tables h.pages tasks spaces fs (Nat.le_of_eq (congrArg BackingStore.nextPage backing).symm),ready,free,sock,h.rows.trans (DescriptorRetryRows.same actor tasks fileTables entries), selected ▸ h.selected,
    fun other => (h.reads other).trans (.of_tables tasks spaces fs backing),
    fun peer => (pid1Entry_of_tasks tasks).trans (h.pending peer)⟩

private theorem setTask {k : KernelData} {i t} (h : State k) (row : k.task? i = some t)
    (u : Task) (self : i = actor) (space : t.space = u.space := by rfl) (proc : t.process = u.process := by rfl) :
    State (k.setTask i u) := by
  refine ⟨peerPages_step h.pages (PageStep.setTask _ _ _ row space),
    ⟨h.ready.root, ?_, h.ready.actions⟩, ⟨h.free.files,h.free.vms⟩, h.sockets,
    h.rows.trans (self ▸ DescriptorRetryRows.set k i u), h.selected,
    fun other => (h.reads other).trans (.of_same (PageStep.setTask _ _ _ row space)),
    fun peer => (pid1Entry_set_other _ _ (self ▸ peer)).trans (h.pending peer)⟩
  rw [task?_setTask]
  split
  · rename_i same
    have was : k.task? pid1 = some t := same ▸ row
    simpa only [was, Option.map_some, proc] using h.ready.init
  · exact h.ready.init

private theorem memory {k u : KernelData} (h : State k) (frame : Procs.MemoryFrame k u)
    (pages : PageStep k u) (edits : StoreEdits k u) : State u := by
  cases frame
  exact ⟨peerPages_step h.pages pages,⟨h.ready.root,h.ready.init,h.ready.actions⟩,⟨h.free.files,h.free.vms⟩,h.sockets,h.rows.trans (.same actor), h.selected,
    fun other => (h.reads other).trans (.of_stores edits other h.selected), h.pending⟩

private theorem copy {k u : KernelData} {addr bytes} (h : State k) (ran : k.copyToUser addr bytes = some u) :
    State u := memory h (Procs.MemoryFrame.copy ran) (PageStep.copyToUser ran) (.copy ran)

private theorem failedStore {k : KernelData} (h : State k) (addr n : Nat) : State (k.failedStore addr n) := by
  refine memory h (Procs.MemoryFrame.failedStore k addr n) ?_ (.failedStore k addr n)
  unfold KernelData.failedStore
  repeat' first | exact PageStep.refl _ | split | dsimp only
  apply List.foldlRecOn (motive := PageStep k) _ _ (.refl _)
  intro g prior index _
  cases copied : g.copyFilePage _ index with
  | none => exact prior
  | some u => exact prior.trans (PageStep.copyFilePage copied)

private theorem block (w : Wait) : Keeps (Syscalls.block w) := by
  intro c last out h ran
  obtain ⟨_, i, t, e, sel, row, _, eq⟩ := Contracts.Attempt.block_run_frame ran
  rw [eq]; exact setTask h row _ (h.selected i sel)

private theorem inspect {P : KernelData → Prop} {α} {f : Context → SysM α}
    (rest : ∀ c, P c.kernel → Files.WriteActions.KernelKeeps P (f c)) :
    Files.WriteActions.KernelKeeps P (get >>= f) :=
  fun {ctx _ _} h ran => rest ctx h h (by simpa only [StateT.run_bind, StateT.run_get, pure_bind] using ran)

private theorem put {P : KernelData → Prop} {k : KernelData} (h : P k) : Files.WriteActions.KernelKeeps P (setKernel k) := by
  rintro _ _ _ _ ⟨⟩; exact h

local macro "copy_step" : tactic => `(tactic| (try dsimp only) <;> first
  | with_reducible exact getState
  | with_reducible exact answer
  | with_reducible apply Files.WriteActions.KernelKeeps.ret (base := State)
  | with_reducible apply Files.WriteActions.KernelKeeps.stop (base := State)
  | with_reducible apply Files.WriteActions.KernelKeeps.branch (base := State)
  | with_reducible apply Files.WriteActions.KernelKeeps.access (base := State)
  | with_reducible refine seq ?_ (fun _ => ?_)
  | split)

private theorem scalar {ctx last : Context} {n addr value b}
    (ran : ((privconst% LinuxUser.Syscalls.UserMemory LinuxUser.Syscalls.writeUserScalar) n addr value).run ctx = .ok (b, last)) (held : State ctx.kernel) : State last.kernel := by
  have failed : Files.WriteActions.KernelKeeps State (failStore addr n) := by
    rintro c _ _ prior ⟨⟩
    exact failedStore prior _ _
  apply (show Files.WriteActions.KernelKeeps State ((privconst% LinuxUser.Syscalls.UserMemory LinuxUser.Syscalls.writeUserScalar) n addr value) from ?_) held ran
  rw [ProvableZdr.Gate.LinuxLemmas.writeUserScalar_def]
  with_reducible refine seq (access ..) (fun _ => ?_)
  with_reducible apply inspect
  intro mid prior
  dsimp only
  split
  · rename_i u stored
    split at stored <;> try contradiction
    repeat' first
      | with_reducible apply put (copy prior stored)
      | with_reducible exact failed
      | with_reducible apply Files.WriteActions.KernelKeeps.succeeds (base := State)
      | copy_step
  · exact seq failed (fun _ => ret _)

/-- The copy-out itself (`writeUserBytesEnd`, lean-x86), complete or partial. -/
private theorem ended (addr : BitVec 64) (bytes : List UInt8) (n : Nat) (full : Bool) :
    Files.WriteActions.KernelKeeps State (writeUserBytesEnd addr bytes n full) := by
  have space : Files.WriteActions.KernelKeeps State getAddressSpace := by unfold getAddressSpace; repeat' copy_step
  have shortFault (n m) : Files.WriteActions.KernelKeeps State (checkShortCopyFault n m) := by
    unfold checkShortCopyFault; repeat' copy_step
  unfold writeUserBytesEnd
  repeat' first
    | (apply put; exact copy (by assumption) (by assumption))
    | with_reducible apply shortFault
    | with_reducible exact space
    | with_reducible apply inspect; intro c old
    | copy_step

/-- Any successful byte copy-out, including a partial store. -/
private theorem write {ctx last : Context} {addr bytes full value}
    (ran : (writeUserBytes addr bytes full).run ctx = .ok (value, last)) (held : State ctx.kernel) : State last.kernel := by
  have counted (n) : Files.WriteActions.KernelKeeps State (writeUserBytesWithCount addr bytes n full) := by
    unfold writeUserBytesWithCount
    repeat' first | with_reducible apply ended | copy_step
  apply (show Files.WriteActions.KernelKeeps State (writeUserBytes addr bytes full) from ?_) held ran
  unfold writeUserBytes
  repeat' first | with_reducible apply counted | copy_step

private theorem loop {α β : Type} (xs : List α) (z : β) (f : α → β → SysM (ForInStep β))
    (each : ∀ x a, Keeps (f x a)) : Keeps (forIn xs z f) := by
  induction xs generalizing z with
  | nil => exact Files.WriteActions.KernelKeeps.ret (base := State) z
  | cons x xs ih =>
    rw [List.forIn_cons]
    apply Files.WriteActions.KernelKeeps.seq (base := State) (each x z)
    rintro (_ | _) <;> first | exact Files.WriteActions.KernelKeeps.ret _ | exact ih _
private theorem range {β : Type} (r : Std.Legacy.Range) (z : β) (f : Nat → β → SysM (ForInStep β))
    (each : ∀ i a, Keeps (f i a)) : Keeps (forIn r z f) := by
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

private theorem signal (target : Tid) (receiver : Task) :
    Keeps (Tkill.send target receiver Signal.SIGPIPE Signal.SI_USER) := by
  intro c last out h ran
  have ready := ((Walk.Ends.signal h.ready target receiver Signal.SIGPIPE Signal.SI_USER (.refl _) ran).1).ready h.ready
  unfold Tkill.send at ran
  obtain ⟨delivery, mid, prep, tail⟩ := run_bind_ok ran
  have eq := io_prepare_kernel (Or.inl rfl) target receiver Signal.SI_USER c mid delivery prep
  have m : State mid.kernel := eq.symm ▸ h
  cases delivery with
  | dropped _ => cases tail; exact m
  | queued info =>
    obtain ⟨_, next, queue, fin⟩ := run_bind_ok tail
    cases fin; cases queue
    exact ⟨peerPages_step m.pages (PageStep.modifyTask _ _ _ (fun _ => rfl)), ready, ⟨m.free.files,m.free.vms⟩,m.sockets,
      m.rows.trans (.modifyPhaseKept _ actor _ _ (fun _ => rfl)), m.selected,
      fun other => (m.reads other).trans (.of_same (PageStep.modifyTask _ _ _ (fun _ => rfl))),
      fun peer => by
        change pid1Entry (mid.kernel.modifyTask target _) = pid1Entry origin
        apply Eq.trans (pid1Entry_modify _ _ _ ?_) (m.pending peer)
        intro task
        rfl⟩
  | fatal =>
    obtain ⟨caller, next, get, body⟩ := run_bind_ok tail
    obtain ⟨rfl, _⟩ := run_getCurrentTask get
    change (Exit.fatal caller.process _).run next = _ at body
    obtain ⟨init, hit, group⟩ := Option.map_eq_some_iff.mp m.ready.init
    have fs := Files.fatal_with_init m.ready.root ⟨init,hit,group⟩ body
    by_cases same : caller.process = .namespaceInit
    · rw [same] at body
      unfold Exit.fatal at body
      simp only [StateT.run_bind,StateT.run_get,pure_bind,Files.check_init_exit_eq,m.ready.root] at body
      contradiction
    have free := (InitSame.fatal_child ⟨init,hit,group⟩ same body).noKvm m.free
    have sock : OnlyVsockSockets last.kernel := fun id s got => m.sockets id s (by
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
      have view := (privconst% ProvableZdr.Gate.Proof.CrossTask ProvableZdr.Gate.Proof.startExit_view)
        next.kernel caller.process proc (.killed Signal.SIGPIPE) (next.kernel.threadsInOrder caller.process)
      have orig : TaskSpaceOrigins next.kernel next.kernel := fun i t row => ⟨t,row,rfl⟩
      have origins := (privconst% ProvableZdr.Gate.Proof.CrossTask ProvableZdr.Gate.Proof.startExitOrigin)
        orig caller.process proc (.killed Signal.SIGPIPE) (next.kernel.threadsInOrder caller.process)
      have stored := Stored.groupExit next.kernel caller.process proc (.killed Signal.SIGPIPE) (next.kernel.threadsInOrder caller.process)
      have page : PageStep next.kernel _ := .of_frame (.of_tables (congrArg Prod.fst view) fs.filesystem origins
        (Nat.le_of_eq (congrArg Prod.snd view).symm))
      exact ⟨peerPages_step m.pages page, ready, free, sock,
        m.rows.trans (.of_schedule actor (ScheduleRows.group_exit ..)),
        (fun _ h => by cases h), fun other => (m.reads other).trans
          (.of_same page (by simp only [KernelData.space?, stored.spaces]) stored.backing),
        fun peer => (pid1Entry_groupExit _ _ (fun t row => (Option.some.inj (hit.symm.trans row)) ▸ group) same).trans (m.pending peer)⟩

/-- `scatterWithCount` takes the copy count and stores each buffer with `writeUserBytesEnd`
(lean-x86). -/
private theorem scatterCount (buffers : List UserBuffer) (bytes : List UInt8) (count : Nat) :
    Keeps (LinuxUser.Syscalls.Files.scatterWithCount buffers bytes count) := by
  unfold LinuxUser.Syscalls.Files.scatterWithCount
  repeat' first | with_reducible apply ended | page_walk

private theorem discarded {α : Type} {op : SysM α} (h : Keeps op) : Keeps (discard op) := by
  rw [show Functor.discard op = (op >>= fun _ => pure ()) from rfl]
  exact Files.WriteActions.KernelKeeps.seq h (fun _ => Files.WriteActions.KernelKeeps.ret _)

private theorem readCount : Keeps LinuxUser.Syscalls.readCount := by
  apply read; unfold LinuxUser.Syscalls.readCount; repeat' reads_step

private theorem socketHeld (file : OpenFileId) : Keeps
    ((privconst% LinuxUser.Syscalls.Socket.Vsock LinuxUser.Syscalls.Socket.Vsock.held) file) := by
  apply read
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Socket.Vsock `LinuxUser.Syscalls.Socket.Vsock.held))))
  unfold heldSocket
  repeat' reads_step
  all_goals rintro _ _ _ ⟨⟩; rfl

private theorem setVsock (id : SocketId) (st : LinuxUser.Socket.VsockState) : Keeps
    ((privconst% LinuxUser.Syscalls.Socket.Vsock LinuxUser.Syscalls.Socket.Vsock.setState) id st) := by
  intro c last v h ran
  have sk := Files.PreservesProtocols.setState id st h.sockets ran
  cases ran; exact tables h (sock := sk)

private theorem socketWait (it : SocketTransfer) (wait : VsockWait) : Keeps
    ((privconst% LinuxUser.Syscalls.Socket.Vsock LinuxUser.Syscalls.Socket.Vsock.waitFor) it wait) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Socket.Vsock `LinuxUser.Syscalls.Socket.Vsock.waitFor))))
  repeat' first | with_reducible apply block | page_walk

private theorem connect (file : OpenFileId) (intr : Bool) : Keeps (Vsock.resumeConnect file intr) := by
  unfold Vsock.resumeConnect
  repeat' first
    | with_reducible apply socketHeld
    | with_reducible apply setVsock
    | with_reducible apply block
    | page_walk

private theorem receive (it : SocketTransfer) (resuming : Bool) : Keeps (Vsock.receive it resuming) := by
  unfold Vsock.receive
  repeat' first
    | with_reducible apply socketHeld
    | with_reducible apply socketWait
    | with_reducible apply setVsock
    | with_reducible exact readCount
    | with_reducible apply scatterCount
    | page_walk

private theorem resumeReceive (it : SocketTransfer) (intr : Bool) :
    Keeps (Vsock.resumeTransfer it false intr) := by
  unfold Vsock.resumeTransfer
  simp only [Bool.false_eq_true, ite_false]
  repeat' first | with_reducible apply receive | with_reducible apply socketHeld | page_walk
private theorem readBuffers (buffers : List UserBuffer) (n : Nat) (fault : Option Nat) :
    Keeps (LinuxUser.Syscalls.Files.readBuffers buffers n fault) := by
  have access (a addr len) : Keeps (checkUserAccess a addr len) :=
    read fun run => Contracts.Attempt.checkUserAccess_keeps _ _ _ _ _ _ run
  unfold LinuxUser.Syscalls.Files.readBuffers
  repeat' first | with_reducible apply access | with_reducible exact read Reads.space | page_walk

private theorem current : Keeps getCurrent := by
  apply read; unfold getCurrent; repeat' reads_step

private theorem brokenPipe (n : Nat) (flags : BitVec 32) : Keeps (Stream.brokenPipe n flags) := by
  unfold Stream.brokenPipe
  repeat' first | with_reducible apply signal | with_reducible exact current | page_walk

/-- `Vsock.send` (lean-x86): no resume flag, outputs through `Network.emit`. -/
private theorem send (it : SocketTransfer) : Keeps (Vsock.send it) := by
  have emit (id output) : Keeps (Socket.Network.emit id output) := by
    unfold Socket.Network.emit; rintro _ _ _ h ⟨⟩; exact h
  have peek (n) : Keeps (LinuxUser.Syscalls.peekAnswers n) := by
    apply read; unfold LinuxUser.Syscalls.peekAnswers; repeat' reads_step
  have gather (bs n) : Keeps (Message.gather bs n) := by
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

private theorem resumeSend (it : SocketTransfer) (intr : Bool) : Keeps (Vsock.resumeTransfer it true intr) := by
  unfold Vsock.resumeTransfer
  simp only [ite_true]
  repeat' first | with_reducible apply send | page_walk
private theorem getPipe (f : OpenFileId) : Keeps
    ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.getPipe) f) := by
  apply read
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.getPipe))))
  repeat' reads_step

private theorem pipeOf (id : PipeId) : Keeps
    ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.pipeOf) id) := by
  apply read
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.pipeOf))))
  repeat' reads_step

private theorem setPipe (id : PipeId) (p : LinuxUser.Pipe) : Keeps
    ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.setPipe) id p) := by
  rintro _ _ _ h ⟨⟩; exact tables h

private theorem notifyReaders (id : PipeId) : Keeps
    ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.notifyReaders) id) := by
  rintro _ _ _ h ⟨⟩; exact tables h

private theorem notifyWriters (id : PipeId) : Keeps
    ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.notifyWriters) id) := by
  rintro _ _ _ h ⟨⟩; exact tables h

private theorem notifyAfterWrite (id : PipeId) (first : Bool) : Keeps
    ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.notifyAfterWrite) id first) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.notifyAfterWrite))))
  repeat' first | with_reducible apply notifyReaders | with_reducible apply notifyWriters | page_walk

set_option maxHeartbeats 1500000 in
private theorem writePass (file : OpenFileId) (opened : OpenFile) (id : PipeId) (buffers : List UserBuffer)
    (count written : Nat) (first : Bool) : Keeps
    ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.writePass) file opened id buffers count written first) := by
  have discardAnswer : Keeps (discard readAnswer) := by
    rintro ⟨k, answers, events, failed, cpu⟩ _ _ st run
    cases answers <;> cases run; exact st
  have writeChoice (n : Nat) : Keeps (Pipe.WriteChoice.read n) := by
    have peek (m : Nat) : Reads (LinuxUser.Syscalls.peekAnswers m) := by
      unfold LinuxUser.Syscalls.peekAnswers; repeat' reads_step
    have drop : Reads (discard readAnswer) := Walk.Reads.discard Walk.Reads.answer
    apply read; unfold Pipe.WriteChoice.read
    repeat' first | with_reducible exact peek _ | with_reducible exact drop | reads_step
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.writePass))))
  repeat' first
    | with_reducible apply pipeOf
    | with_reducible apply signal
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
    Keeps (Pipe.resumeWrite file buffers count written) := by
  unfold Pipe.resumeWrite
  repeat' first | with_reducible apply getPipe | with_reducible apply writePass | page_walk

private theorem pipeRead (file : OpenFileId) (bs : List UserBuffer) (n : Nat) : Keeps (Pipe.resumeRead file bs n) := by
  have ofCount (a c : Nat) : Keeps (Pipe.ReadChoice.ofCount a c) := by
    apply read; unfold Pipe.ReadChoice.ofCount; repeat' reads_step
  unfold Pipe.resumeRead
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

private theorem interruptRead (file : OpenFileId) : Keeps (Pipe.interruptRead file) := by
  unfold Pipe.interruptRead
  repeat' first | with_reducible apply getPipe | with_reducible apply pipeOf | page_walk

private theorem interruptWrite (file : OpenFileId) (written : Nat) : Keeps (Pipe.interruptWrite file written) := by
  unfold Pipe.interruptWrite
  repeat' first
    | with_reducible apply getPipe | with_reducible apply pipeOf
    | with_reducible apply notifyAfterWrite | page_walk

private theorem sleepInterrupt (timer : Sleep) : Keeps (Time.Nanosleep.interrupt timer) := by
  have clock (cl : Clock) : Keeps (Time.readTime cl) := by
    intro c last out h ran
    obtain ⟨_,eq⟩ := Contracts.Sink.read_time_kernel ran
    rw [eq]; exact tables h
  have bytes (addr bs full) : Keeps (writeUserBytes addr bs full) := fun h ran => write ran h
  unfold Time.Nanosleep.interrupt
  cases timer.remainder <;> repeat' first | with_reducible apply bytes | with_reducible apply clock | page_walk

private theorem wait (target : WaitTarget) (address usage : BitVec 64) : Keeps (Wait4.resume target address usage) := by
  intro c last out h ran
  unfold Wait4.resume at ran
  rw [Contracts.Attempt.doWait_def] at ran
  obtain ⟨caller,mid,get,tail⟩ := run_bind_ok (a := getCurrentTask) ran
  obtain ⟨rfl,_⟩ := run_getCurrentTask get
  have body := Transfers.run_get_bind tail
  have account (pid parent : ProcessId) (total : ResourceUsage) : Keeps (setKernel
      ((mid.kernel.reapProcess pid).modifyProcess parent (fun p => {p with reapedUsage := p.reapedUsage.add total}))) := by
    rintro _ _ _ _ ⟨⟩
    let k := mid.kernel
    have origins : TaskSpaceOrigins k (k.reapProcess pid) := by
      intro i t row
      simp only [KernelData.reapProcess,KernelData.task?,Std.TreeMap.get?_eq_getElem?,Std.TreeMap.getElem?_map] at row
      obtain ⟨b,hit,rfl⟩ := Option.map_eq_some_iff.mp row
      refine ⟨b,hit,?_⟩
      repeat' first | rfl | split
    have pf : PageStep k (k.reapProcess pid) := .of_frame (.of_tables rfl rfl origins (Nat.le_refl _))
    have safe := (Handled.reap k pid).ready h.ready
    let update (p : Process) := {p with reapedUsage := p.reapedUsage.add total}
    change State ((k.reapProcess pid).modifyProcess parent update)
    exact ⟨peerPages_step h.pages (pf.trans (PageStep.modifyProcess _ parent update)),
      (Handled.modifyProcess _ parent update (fun _ => rfl)).ready safe,
      ⟨h.free.files,h.free.vms⟩,h.sockets,
      h.rows.trans ((DescriptorRetryRows.reap k actor pid).trans (.same actor)), h.selected,
      fun other => (h.reads other).trans (.of_same (pf.trans (PageStep.modifyProcess _ parent update))),
      fun peer => (pid1Entry_reap k pid).trans (h.pending peer)⟩
  have select {α : Type} (f : α → ProcessId) (hd : α) (tl : List α) : Keeps (selectChild f hd tl) :=
    read fun run => Contracts.Attempt.selectChild_keeps _ _ _ _ _ _ run
  have usageRead : Keeps (LinuxUser.Syscalls.Wait4.UsageChoice.read) :=
    read fun run => Contracts.Attempt.readUsage_keeps _ _ _ run
  have status (core st) : Keeps ((privconst% LinuxUser.Syscalls.Wait4 LinuxUser.Syscalls.Wait4.statusWord) core st) :=
    read fun run => (Contracts.Attempt.statusWord_spec run).1
  have bytes (addr bs full) : Keeps (writeUserBytes addr bs full) := fun h run => write run h
  have word (addr val) : Keeps (writeUser32 addr val) := fun h run => scalar (n := 4) run h
  suffices stays : Keeps _ from stays h body
  repeat' first
    | with_reducible apply account | with_reducible apply select | with_reducible exact usageRead
    | with_reducible apply status | with_reducible apply bytes | with_reducible apply word
    | with_reducible apply block | page_walk

set_option maxHeartbeats 1400000 in
private theorem chosen {tid t e w op} (gate : GateWait w) (pick : Resume.ChosenBody tid t e w op) : Keeps op := by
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

end

local notation "State" => Resources

private theorem releaseOne {k : KernelData} (file : OpenFileId) (h : State k) :
    State (k.releaseOpenFile file) ∧ ParentReads k (k.releaseOpenFile file) := by
  have ready := (Handled.of_quiet (Quiet.releaseOpenFile_quiet k file)).ready h.2.1
  have sock := (Files.release_file_survivors k file).protocols h.2.2.2
  have kept := KernelData.releaseOpenFile_kept h.2.2.1 file
  exact ⟨⟨peerPages_of_tables h.1 kept.tasks kept.spaces kept.fileSystem
      (Nat.le_of_eq (congrArg BackingStore.nextPage kept.backing).symm), ready, kept.noKvm, sock⟩,
    ParentReads.of_tables kept.tasks kept.spaces kept.fileSystem kept.backing⟩

private theorem releaseMany {k u : KernelData} {files es} (h : State k)
    (ran : k.releaseOpenFilesChecked files = .ok (u,es)) : State u ∧ EntriesKept k u ∧ ParentReads k u := by
  obtain ⟨fold, -⟩ := KernelData.releaseOpenFilesChecked_ok ran
  exact KernelData.releaseFold_rec (fun g => State g ∧ EntriesKept k g ∧ ParentReads k g)
    ⟨h, .refl k, .refl k⟩ (fun g file v held _ e => by
      subst e
      obtain ⟨next, preserved⟩ := releaseOne file held.1
      exact ⟨next, held.2.1.trans (EntriesKept.releasePure file held.1.2.2.1), held.2.2.trans preserved⟩) fold

private theorem traced {k u : KernelData} {tid t e w} (h : State k) (gate : GateWait w)
    (row : k.task? tid = some t) (trace : Resume.RetryTrace k u tid t e w) :
    State u ∧ DescriptorRetryRows tid k u ∧ (tid ≠ pid1 → ParentReads k u) ∧
      (tid ≠ pid1 → pid1Entry u = pid1Entry k) := by
  cases trace with
  | @intro op c mid out committed es pick src ran rec release =>
    have start : BodyState tid k (Resume.started k tid t e) := by
      refine ⟨peerPages_step h.1 ((PageStep.current k (some tid)).trans
        (PageStep.setTask _ _ _ row rfl)), ⟨h.2.1.root, ?_, h.2.1.actions⟩,
        ⟨h.2.2.1.files,h.2.2.1.vms⟩,h.2.2.2,
        (DescriptorRetryRows.same (k := k) (u := {k with current := some tid}) tid).trans (.set _ tid _),
        (fun i h => Option.some.inj h.symm), fun _ => .of_same ((PageStep.current k (some tid)).trans
          (PageStep.setTask _ _ _ row rfl)), fun peer => pid1Entry_set_other _ _ peer⟩
      unfold Resume.started
      rw [task?_setTask]
      split
      · rename_i eq; subst tid; simpa only [row, Option.map_some] using h.2.1.init
      · exact h.2.1.init
    have acted := chosen gate pick (src ▸ start) ran
    have recorded : BodyState tid k committed := by
      cases rec with
      | returns i t v sel found => exact setTask acted found _ (acted.selected i sel)
      | blocked | exits => exact acted
    let final := {committed with current := Resume.restoredSelection k committed out}
    have state : State final := ⟨peerPages_step recorded.pages (PageStep.current committed (Resume.restoredSelection k committed out)),
      ⟨recorded.ready.root,recorded.ready.init,recorded.ready.actions⟩,
      ⟨recorded.free.files,recorded.free.vms⟩,recorded.sockets⟩
    have quiet := Resume.releaseMany (.inl state.2.2.2) release
    obtain ⟨resources, entries, reads⟩ := releaseMany state release
    exact ⟨resources, recorded.rows.trans
      ((DescriptorRetryRows.same (k := committed) (u := final) tid).trans (.same tid quiet.tasks quiet.tables entries)),
      fun other => ((recorded.reads other).trans (.of_same (PageStep.current committed _))).trans reads,
      fun peer => (pid1Entry_of_tasks quiet.tasks).trans (recorded.pending peer)⟩

private theorem completed {tid : Tid} {c last : Context} {v} (h : State c.kernel)
    (waits : ∀ t e w, c.kernel.task? tid = some t → t.phase = .blocked e w → GateWait w)
    (ran : (withDriverReleaseOnCompletion tid (resumeStep tid)).run c = .ok (v,last)) :
    State last.kernel ∧ DescriptorRetryRows tid c.kernel last.kernel ∧ (tid ≠ pid1 → ParentReads c.kernel last.kernel) ∧
      (tid ≠ pid1 → pid1Entry last.kernel = pid1Entry c.kernel) := by
  unfold withDriverReleaseOnCompletion at ran
  have tail := Transfers.run_get_bind ran
  split at tail
  rotate_left
  · cases tail
  obtain ⟨value,mid,act,tail⟩ := run_bind_ok tail
  obtain ⟨t,e,w,found,phase,_,_,trace⟩ := Resume.resumeStep_trace h.2.1 h.2.2.2 waits act
  have done_ := traced h (waits _ _ _ found phase) found trace
  have tail := Transfers.run_get_bind tail
  split at tail
  · obtain ⟨_,next,sweep,fin⟩ := run_bind_ok tail
    cases fin
    change Kvm.releaseUnheld _ mid = .ok (_,_) at sweep
    rw [VM.releaseUnheld_run_of_allKvmReferenced _ _ done_.1.2.2.1.allKvmReferenced] at sweep
    cases sweep; exact done_
  · cases tail; exact done_


/-- The successful retry body preserves every isolated non-file parent page, including
the final release of wait-held descriptions and any driver completion. -/
theorem completed_peer_reads {tid : Tid} {c last : Context} {v} (pages : peerPages c.kernel)
    (ready : Files.DeliveryReady c.kernel) (free : VM.NoKvm c.kernel) (sockets : OnlyVsockSockets c.kernel)
    (waits : ∀ t e w, c.kernel.task? tid = some t → t.phase = .blocked e w → GateWait w)
    (peer : tid ≠ pid1) (ran : (withDriverReleaseOnCompletion tid (resumeStep tid)).run c = .ok (v,last)) :
    ParentReads c.kernel last.kernel := (completed ⟨pages,ready,free,sockets⟩ waits ran).2.2.1 peer

/-- Carry pages, signal-delivery readiness, KVM exclusion and socket protocols through
retry growth, the chosen wait body, release of held files and driver completion. -/
theorem growing_pending_descriptors {tid : Tid} {c last : Context} {v}
    (pages : peerPages c.kernel) (ready : Files.DeliveryReady c.kernel)
    (free : VM.NoKvm c.kernel) (sockets : OnlyVsockSockets c.kernel)
    (waits : ∀ t e w, c.kernel.task? tid = some t → t.phase = .blocked e w → GateWait w)
    (body : (Syscalls.resume tid).run c = .ok (v,last)) :
    peerPages last.kernel ∧ Files.DeliveryReady last.kernel ∧ VM.NoKvm last.kernel ∧
      OnlyVsockSockets last.kernel ∧ DescriptorRetryRows tid c.kernel last.kernel ∧
      (tid ≠ pid1 → pid1Entry last.kernel = pid1Entry c.kernel) := by
  have held : State c.kernel := ⟨pages,ready,free,sockets⟩
  generalize sourceEq : c.kernel = source at ⊢
  have chain : DescriptorRetryRows tid source c.kernel := sourceEq ▸ DescriptorRetryRows.refl tid c.kernel
  have saved : pid1Entry c.kernel = pid1Entry source := sourceEq ▸ rfl
  unfold Syscalls.resume growingStacks at body
  dsimp only [StateT.run] at body
  generalize fuelEq : c.answers.length + 1 = fuel at body
  generalize stateEq : c.kernel = state at body held waits chain saved
  generalize ansEq : c.answers = ans at body
  clear fuelEq stateEq ansEq
  induction fuel generalizing state ans with
  | zero => contradiction
  | succ fuel ih =>
    conv at body => lhs; whnf
    split at body
    · rename_i sp start n remaining failed
      dsimp only at body
      split at body
      · rename_i stack lookup
        have page := PageStep.retryGrowth lookup
        have grown : State (StackGrowth.grow state ⟨sp⟩ start n stack.permissions stack.kind) := by
          refine ⟨peerPages_step held.1 page,?_⟩
          unfold StackGrowth.grow; split <;>
            exact ⟨⟨held.2.1.root,held.2.1.init,held.2.1.actions⟩,⟨held.2.2.1.files,held.2.2.1.vms⟩,held.2.2.2⟩
        apply ih _ grown _ (chain.trans (by unfold StackGrowth.grow; split <;> exact .same tid)) (by unfold StackGrowth.grow; split <;> exact saved) _ body
        unfold StackGrowth.grow; split <;> exact waits
      · contradiction
    · rename_i v' mid success
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Except.ok.inj body)
      obtain ⟨⟨pp, ready, free, sock⟩, rows, _, pending⟩ := completed (last := mid) held waits success
      exact ⟨pp, ready, free, sock, chain.trans rows, fun peer => (pending peer).trans saved⟩
    · contradiction

theorem growing_descriptors {tid : Tid} {c last : Context} {v}
    (pages : peerPages c.kernel) (ready : Files.DeliveryReady c.kernel)
    (free : VM.NoKvm c.kernel) (sockets : OnlyVsockSockets c.kernel)
    (waits : ∀ t e w, c.kernel.task? tid = some t → t.phase = .blocked e w → GateWait w)
    (body : (Syscalls.resume tid).run c = .ok (v,last)) :
    peerPages last.kernel ∧ Files.DeliveryReady last.kernel ∧ VM.NoKvm last.kernel ∧
      OnlyVsockSockets last.kernel ∧ DescriptorRetryRows tid c.kernel last.kernel := by
  obtain ⟨pp, rdy, nk, net, rows, _⟩ := growing_pending_descriptors pages ready free sockets waits body
  exact ⟨pp, rdy, nk, net, rows⟩

theorem growing_rows {tid : Tid} {c last : Context} {v}
    (pages : peerPages c.kernel) (ready : Files.DeliveryReady c.kernel)
    (free : VM.NoKvm c.kernel) (sockets : OnlyVsockSockets c.kernel)
    (waits : ∀ t e w, c.kernel.task? tid = some t → t.phase = .blocked e w → GateWait w)
    (body : (Syscalls.resume tid).run c = .ok (v,last)) :
    peerPages last.kernel ∧ Files.DeliveryReady last.kernel ∧ VM.NoKvm last.kernel ∧
      OnlyVsockSockets last.kernel ∧ RetryRows tid c.kernel last.kernel := by
  obtain ⟨p, r, f, s, rows⟩ := growing_descriptors pages ready free sockets waits body
  exact ⟨p, r, f, s, rows.passive⟩

end Retry
end ProvableZdr.Gate.Proof.Fields.PeerPages
