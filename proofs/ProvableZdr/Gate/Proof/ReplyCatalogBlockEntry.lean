import ProvableZdr.Gate.Proof.ReplyCatalogCases
import ProvableZdr.Gate.Contracts.Attempt.Wait
import ProvableZdr.Gate.Proof.Files.Connect
import ProvableZdr.Gate.Proof.Files.Dispatch

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls LinuxUserPrelude LinuxUserProofs

open Contracts.Attempt LinuxUserProofs.VM LinuxUserProofs.EngineProjection

/-- A blocked dispatch skips the release sweep and returns the handler's kernel. -/
theorem blocked_catalog_handler {op : RawArguments → SysM Outcome} {nr raw k answers cpu out}
    (which : catalog.lookup nr = some op) (ran : Syscalls.execute k nr raw answers cpu = .ok out)
    (blocked : out.outcome = .blocked) :
    ∃ last, (op raw).run ⟨k,answers,[],none,cpu⟩ = .ok (.blocked,last) ∧ out.kernel = last.kernel := by
  unfold Syscalls.execute at ran
  rw [which] at ran
  unfold runOutcome at ran
  dsimp only [Bind.bind,Except.bind] at ran
  split at ran <;> try contradiction
  rename_i pair tested
  obtain ⟨outcome,ctx⟩ := pair
  split at ran <;> try contradiction
  cases ran
  change outcome = .blocked at blocked
  subst outcome
  unfold withDriverReleaseOnReturn at tested
  obtain ⟨o,mid,rawRan,rest⟩ := run_bind_ok tested
  have ended : o = .blocked ∧ ctx = mid := by
    cases o <;> dsimp only at rest <;> first
      | (cases rest; exact ⟨rfl,rfl⟩)
      | (obtain ⟨_,_,_,rest⟩ := run_bind_ok rest
         obtain ⟨_,_,_,last⟩ := run_bind_ok rest
         cases last)
      | cases rest
  obtain ⟨rfl,rfl⟩ := ended
  exact ⟨_, rawRan, rfl⟩

/-- Recover the exact blocking body after stack growth. Growth retains the
input task table, and a blocked result skips driver release. -/
theorem blocked_catalog_body_at {op : RawArguments → SysM Outcome} {nr raw k answers cpu out}
    (site : KernelData → Prop) (base : site k)
    (grow : ∀ u id st count pm kind, site u → site (StackGrowth.grow u id st count pm kind))
    (which : catalog.lookup nr = some (fun a => growingStacks (op a)))
    (ran : Syscalls.execute k nr raw answers cpu = .ok out) (blocked : out.outcome = .blocked) :
    ∃ start last : Context, (SameTables k start.kernel ∧ site start.kernel) ∧
      (op raw).run start = .ok (.blocked,last) ∧ out.kernel = last.kernel := by
  obtain ⟨mid, rawRan, eq⟩ := blocked_catalog_handler which ran blocked
  rw [eq]
  exact growing_stacks_post (op raw) (fun u => SameTables k u ∧ site u)
    (fun v u => ∃ start last : Context, (SameTables k start.kernel ∧ site start.kernel) ∧
      (op raw).run start = .ok (v,last) ∧ u = last.kernel)
    (fun start _ last prior body => ⟨start,last,prior,body,rfl⟩)
    (fun kk id st count pm kind prior => ⟨prior.1.trans (sameTables_grow kk id st count pm kind),grow kk id st count pm kind prior.2⟩)
    ⟨SameTables.refl k,base⟩ rawRan

theorem blocked_catalog_body {op : RawArguments → SysM Outcome} {nr raw k answers cpu out}
    (which : catalog.lookup nr = some (fun a => growingStacks (op a)))
    (ran : Syscalls.execute k nr raw answers cpu = .ok out) (blocked : out.outcome = .blocked) :
    ∃ start last : Context, SameTables k start.kernel ∧
      (op raw).run start = .ok (.blocked,last) ∧ out.kernel = last.kernel := by
  obtain ⟨s,u,⟨tables,_⟩,body,result⟩ := blocked_catalog_body_at (fun _ => True) trivial
    (fun _ _ _ _ _ _ _ => trivial) which ran blocked
  exact ⟨s,u,tables,body,result⟩

/-- The pipe lookup immediately before the shared write/writev reader test
preserves the reader through that test, including on a resumed pass. -/
theorem pipe_write_pass_reader {ctx next : Context} {sink : PipeId} {pipe : LinuxUser.Pipe}
    (reader : ctx.kernel.pipeHasReader sink = true)
    (looked : ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.pipeOf) sink).run ctx =
      .ok (pipe,next)) : (!next.kernel.pipeHasReader sink) = false := by
  revert looked
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.pipeOf))))
  intro looked
  obtain ⟨value,mid,got,tail⟩ := run_bind_ok looked
  cases got
  cases h : ctx.kernel.pipe? sink <;> simp only [h] at tail
  · cases tail
  · cases tail; simp [reader]

namespace BlockEntry
open LinuxUser.Syscalls.Time

variable {allowSend : Bool}

private def Holds (allowSend : Bool) (e : SyscallEntry) (k : KernelData) : Prop :=
  k.current = some pid1 ∧ ∃ t, k.task? pid1 = some t ∧
    (t.phase = .syscall e ∨ ∃ w, t.phase = .blocked e w ∧
      ∀ it, w = .socket (.vsock (.send it)) → allowSend = true)

/-- A non-sending handler retains the saved entry and cannot park PID 1 on VSOCK send. -/
def NonSendEntry (e : SyscallEntry) (k : KernelData) : Prop :=
  ∀ t entry wait, k.task? pid1 = some t → t.phase = .blocked entry wait →
    entry = e ∧ ∀ it, wait ≠ .socket (.vsock (.send it))

private theorem nonSend_of_holds {k e} (frame : Holds false e k) : NonSendEntry e k := by
  obtain ⟨_, prior, was, phase⟩ := frame
  intro t entry wait found blocked
  cases Option.some.inj (was.symm.trans found)
  rw [blocked] at phase
  rcases phase with pending | ⟨_, eq, license⟩
  · cases pending
  · cases eq
    exact ⟨rfl, fun it same => Bool.noConfusion (license it same)⟩

theorem NonSendEntry.number {k e} (frame : NonSendEntry e k) :
    ∀ t entry wait, k.task? pid1 = some t → t.phase = .blocked entry wait →
      Engine.syscallNumber entry.context = Engine.syscallNumber e.context :=
  fun t entry wait found blocked => congrArg (fun x : SyscallEntry => Engine.syscallNumber x.context)
    (frame t entry wait found blocked).1

private def Keeps (allowSend : Bool) {α} (a : SysM α) : Prop :=
  ∀ {e ctx last v}, Holds allowSend e ctx.kernel → a.run ctx = .ok (v,last) → Holds allowSend e last.kernel

private theorem seq {α β} {a : SysM α} {f : α → SysM β}
    (first : Keeps allowSend a) (next : ∀ x, Keeps allowSend (f x)) : Keeps allowSend (a >>= f) := by
  intro e ctx last v h ran
  obtain ⟨x,mid,left,right⟩ := run_bind_ok ran
  exact next x (first h left) right

private theorem ret {α} (x : α) : Keeps allowSend (pure x) := by rintro _ _ _ _ h ⟨⟩; exact h
private theorem stop {α} (err : Stop) : Keeps allowSend (throw err : SysM α) := by rintro _ _ _ _ _ ⟨⟩
private theorem getState : Keeps allowSend (get : SysM Context) := by rintro _ _ _ _ h ⟨⟩; exact h
private theorem answer : Keeps allowSend readAnswer := by
  rintro _ ⟨_,answers,_,_,_⟩ _ _ h ran
  cases answers <;> cases ran; exact h
private theorem access (a addr n) : Keeps allowSend (checkUserAccess a addr n) := by
  intro e ctx last v h ran
  rwa [checkUserAccess_keeps a addr n ctx v last ran]

private theorem blocking (w : Wait)
    (license : ∀ it, w = .socket (.vsock (.send it)) → allowSend = true) : Keeps allowSend (block w) := by
  rintro e ctx last v ⟨cur,t,found,old⟩ ran
  obtain ⟨_,tid,t',en,selected,present,phase,kernel⟩ := block_run_frame ran
  obtain rfl := Option.some.inj (selected.symm.trans cur)
  obtain rfl := Option.some.inj (present.symm.trans found)
  rcases old with orig | ⟨_,orig,_⟩
  · obtain rfl := Task.Phase.syscall.inj (phase.symm.trans orig)
    rw [kernel]
    exact ⟨by simpa [KernelData.setTask] using cur,{t' with phase := .blocked en w},by simp [LinuxUserProofs.task?_setTask],.inr ⟨w,rfl,license⟩⟩
  · rw [phase] at orig; contradiction

private theorem reset : Keeps allowSend (modifyCurrentTask fun t => {t with restartBlock := none}) := by
  rintro e ctx last v ⟨cur,t,found,old⟩ ran
  have body : (modifyCurrentTask fun t => {t with restartBlock := none}).run ctx =
      .ok ((),{ctx with kernel := ctx.kernel.setTask pid1 {t with restartBlock := none}}) := by
    simp [modifyCurrentTask,getCurrentTask,getCurrent,modifyKernel,setKernel,KernelData.currentTask?,cur,found,
      bind,StateT.bind,get,getThe,MonadStateOf.get,StateT.get,pure,StateT.pure,StateT.run,
      Except.bind,Except.pure,modify,modifyGet,MonadStateOf.modifyGet,StateT.modifyGet]
  rw [body] at ran
  cases ran
  exact ⟨by simpa [KernelData.setTask] using cur,{t with restartBlock := none},by simp [LinuxUserProofs.task?_setTask],old⟩

local macro "entry_step" : tactic => `(tactic| (try dsimp only) <;> first
  | with_reducible exact getState | with_reducible exact answer | with_reducible apply ret
  | with_reducible apply stop | with_reducible refine seq ?_ (fun _ => ?_) | split)

private theorem timer (id : Int) (abs : Bool) : Keeps allowSend
    ((privconst% LinuxUser.Syscalls.Time.Nanosleep LinuxUser.Syscalls.Time.Nanosleep.timerClock) id abs) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Time.Nanosleep `LinuxUser.Syscalls.Time.Nanosleep.timerClock))))
  repeat' entry_step

private theorem read (addr) : Keeps allowSend (readUserTimeSpec addr) := by
  have space : Keeps allowSend getAddressSpace := by unfold getAddressSpace; repeat' entry_step
  have succeeds (err) : Keeps allowSend (readSucceedsOr err) := by unfold readSucceedsOr; repeat' entry_step
  unfold readUserTimeSpec readUserBytes
  repeat' first | with_reducible apply access | with_reducible exact space | with_reducible apply succeeds | entry_step

private theorem deadline (clock n) : Keeps allowSend (deadlineIn clock n) := by
  have set (ts : TimeState) : Keeps allowSend (setTime ts) := by rintro _ _ _ _ h ⟨⟩; exact h
  have time : Keeps allowSend (readTime clock) := by
    unfold readTime
    repeat' first | with_reducible apply set | entry_step
  unfold deadlineIn
  repeat' first | with_reducible exact time | entry_step

private theorem sleep (a) : Keeps allowSend (Nanosleep.execute a) := by
  have task : Keeps allowSend getCurrentTask := by unfold getCurrentTask; repeat' entry_step
  unfold Nanosleep.execute
  repeat' first
    | with_reducible apply timer | with_reducible apply read | with_reducible exact reset
    | with_reducible apply deadline | with_reducible exact task | with_reducible exact blocking _ (fun _ eq => by cases eq) | entry_step

theorem clock_nanosleep_blocked_wait {k : KernelData} {answers cpu out}
    (call : KernelData.PendingSyscall k pid1)
    (ran : Syscalls.execute k 230 (Engine.syscallArguments call.entry.context) answers cpu = .ok out)
    (blocked : out.outcome = .blocked) :
    NonSendEntry call.entry out.kernel := by
  obtain ⟨start,last,tables,body,result⟩ := blocked_catalog_body
    (op := fun raw => Nanosleep.execute (Nanosleep.Arguments.decode raw)) rfl ran blocked
  have phase : call.task.phase = .syscall call.entry := by
    have ok := call.pending
    change call.task.phase.syscallEntry?.isSome = true at ok
    cases eq : call.task.phase <;> simp [eq,Task.Phase.syscallEntry?] at ok
    simp [KernelData.PendingSyscall.entry,eq,Task.Phase.syscallEntry?]
  have found : start.kernel.task? pid1 = some call.task := by
    change start.kernel.tasks.get? _ = _
    rw [tables.tasks]
    exact Option.eq_some_of_isSome call.present
  rw [result]
  exact nonSend_of_holds (sleep _ ⟨tables.current.trans call.selected, _, found, .inl phase⟩ body)

open LinuxUser.Syscalls.Socket LinuxUser.Syscalls.Files

private theorem errors (es) : Keeps allowSend (readErrorAnswer? es) := by unfold readErrorAnswer?; repeat' entry_step
private theorem space : Keeps allowSend getAddressSpace := by unfold getAddressSpace; repeat' entry_step
private theorem succeeds (err) : Keeps allowSend (readSucceedsOr err) := by unfold readSucceedsOr; repeat' entry_step
private theorem table : Keeps allowSend getFileTable := by unfold getFileTable; repeat' entry_step
private theorem desc (k : KernelData) (t : FileTable) (n : Nat) : Keeps allowSend (descriptorContext? k t n) := by
  unfold descriptorContext?
  repeat' entry_step

private theorem connect (fd id sock st bytes nonblocking) : Keeps allowSend (Vsock.connect fd id sock st bytes nonblocking) := by
  have setState (i st) : Keeps allowSend ((privconst% LinuxUser.Syscalls.Socket.Vsock
    LinuxUser.Syscalls.Socket.Vsock.setState) i st) := by rintro _ _ _ _ h ⟨⟩; exact h
  have emit (i evt) : Keeps allowSend (LinuxUser.Syscalls.Socket.Network.emit i evt) := by rintro _ _ _ _ h ⟨⟩; exact h
  have task : Keeps allowSend getCurrentTask := by unfold getCurrentTask; repeat' entry_step
  have orGap (es us gap) : Keeps allowSend (readErrorAnswerOrGap? es us gap) := by
    unfold readErrorAnswerOrGap? noAnswerLeft; repeat' entry_step
  have await (file) : Keeps allowSend ((privconst% LinuxUser.Syscalls.Socket.Vsock
      LinuxUser.Syscalls.Socket.Vsock.awaitConnection) file) := by
    run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
      `LinuxUser.Syscalls.Socket.Vsock `LinuxUser.Syscalls.Socket.Vsock.awaitConnection))))
    repeat' first | with_reducible exact task | with_reducible exact blocking _ (fun _ eq => by cases eq) | entry_step
  unfold Vsock.connect
  repeat' (try simp only [Bool.false_eq_true,ite_false,ite_true,pure_bind]) <;> first
    | with_reducible apply setState | with_reducible apply emit | with_reducible apply errors
    | with_reducible apply orGap | with_reducible apply await | with_reducible exact task | with_reducible exact blocking _ (fun _ eq => by cases eq) | entry_step

private def OnVsock (allowSend : Bool) {α : Type} (body : SysM α) : Prop := ∀ {ctx last v}, OnlyVsockSockets ctx.kernel → ∀ {e}, Holds allowSend e ctx.kernel →
  body.run ctx = .ok (v,last) → Holds allowSend e last.kernel
private theorem always {α} {op : SysM α} (frame : Keeps allowSend op) : OnVsock allowSend op := by
  intro ctx last v vsock e h ran
  exact frame h ran
private theorem before {α β} {op : SysM α} {f : α → SysM β} (frame : Keeps allowSend op)
    (protocol : Files.PreservesProtocols op) (rest : ∀ x, OnVsock allowSend (f x)) : OnVsock allowSend (op >>= f) := by
  intro ctx last v old e h ran
  obtain ⟨x,mid,read,ending⟩ := run_bind_ok ran
  exact rest x (protocol old read) (frame h read) ending
/-- On main every socket is AF_VSOCK (`Socket.ProtocolState` has the one constructor). -/
private theorem all_vsock (k : KernelData) : OnlyVsockSockets k := by
  intro _ sock _
  cases h : sock.protocolState with
  | vsock st => exact ⟨st, h⟩
private theorem socket_case {α} (file : OpenFile) {f : Except Errno (SocketId × LinuxUser.Socket) → SysM α}
    (bad : ∀ err, OnVsock allowSend (f (.error err)))
    (good : ∀ id sock st, sock.protocolState = .vsock st → OnVsock allowSend (f (.ok (id,sock)))) :
    OnVsock allowSend (socketFromFile file >>= f) := by
  intro ctx last value prior e h ran
  obtain ⟨x,mid,read,ending⟩ := run_bind_ok ran
  have keep : Keeps allowSend (socketFromFile file) := by unfold socketFromFile; repeat' entry_step
  rcases x with err | ⟨id,sock⟩
  · exact bad err (all_vsock _) (keep h read) ending
  · cases kind : sock.protocolState with
    | vsock st => exact good id sock st kind (all_vsock _) (keep h read) ending

private theorem description (fd) : Keeps allowSend (LinuxUser.Syscalls.Files.openDescription? fd) := by
  unfold LinuxUser.Syscalls.Files.openDescription?
  repeat' first | with_reducible exact table | with_reducible apply desc | entry_step

private theorem description_protocol (fd) : Files.PreservesProtocols (LinuxUser.Syscalls.Files.openDescription? fd) :=
  (privconst% ProvableZdr.Gate.Proof.Files.Connect ProvableZdr.Gate.Proof.Files.open_description) fd

private theorem bytes (addr n) : Keeps allowSend (readUserBytes addr n) := by
  unfold readUserBytes
  repeat' first | with_reducible apply access | with_reducible exact space
                | with_reducible apply succeeds | entry_step
private theorem optional_bytes (c : Prop) [Decidable c] (addr n) :
    Keeps allowSend (if c then pure (some []) else readUserBytes addr n) ∧
    Files.PreservesProtocols (if c then pure (some []) else readUserBytes addr n) := by
  split <;> first | exact ⟨ret _,Files.PreservesProtocols.pure _⟩ | exact ⟨bytes _ _,Files.read_bytes _ _⟩

set_option maxHeartbeats 1900000 in
private theorem body (args : Connect.Arguments) : OnVsock allowSend (Connect.execute args) := by
  unfold Connect.execute
  repeat' (try dsimp only) <;> (try simp only [pure_bind,Bool.false_eq_true,ite_false,ite_true]) <;> first
    | with_reducible exact always (connect ..)
    | with_reducible apply always (ret _)
    | with_reducible apply always (stop _)
    | (rw [‹LinuxUser.Socket.protocolState _ = .vsock _›])
    | with_reducible refine socket_case _ (fun _ => ?_) (fun _ _ _ kind => ?_)
    | with_reducible refine before (description _) (description_protocol _) (fun _ => ?_)
    | with_reducible refine before (bytes _ _) (Files.read_bytes _ _) (fun _ => ?_)
    | with_reducible refine before (optional_bytes _ _ _).1 (optional_bytes _ _ _).2 (fun _ => ?_)
    | with_reducible refine before (errors _) (Files.PreservesProtocols.readError _) (fun _ => ?_)
    | split

theorem connect_blocked_wait {k : KernelData} {answers cpu out}
    (call : KernelData.PendingSyscall k pid1) (vsock : OnlyVsockSockets k)
    (ran : Syscalls.execute k 42 (Engine.syscallArguments call.entry.context) answers cpu = .ok out)
    (blocked : out.outcome = .blocked) :
    NonSendEntry call.entry out.kernel := by
  obtain ⟨start,last,⟨tables,sockets⟩,ranBody,result⟩ := blocked_catalog_body_at
    (op := fun raw => Connect.execute (Connect.Arguments.decode raw)) OnlyVsockSockets vsock
    (fun u id st n pm kind old => by unfold StackGrowth.grow; split <;> exact old) rfl ran blocked
  have phase : call.task.phase = .syscall call.entry := by
    have ok := call.pending
    change call.task.phase.syscallEntry?.isSome = true at ok
    cases eq : call.task.phase <;> simp [eq,Task.Phase.syscallEntry?] at ok
    simp [KernelData.PendingSyscall.entry,eq,Task.Phase.syscallEntry?]
  have found : start.kernel.task? pid1 = some call.task := by
    change start.kernel.tasks.get? _ = _
    rw [tables.tasks]
    exact Option.eq_some_of_isSome call.present
  rw [result]
  exact nonSend_of_holds (body _ sockets ⟨tables.current.trans call.selected,_,found,.inl phase⟩ ranBody)

theorem connect_catalog_block_entry {k : KernelData} {answers cpu out}
    (call : KernelData.PendingSyscall k pid1) (vsock : OnlyVsockSockets k)
    (ran : Syscalls.execute k 42 (Engine.syscallArguments call.entry.context) answers cpu = .ok out)
    (blocked : out.outcome = .blocked) :
    ∀ task entry wait, out.kernel.task? pid1 = some task → task.phase = .blocked entry wait →
      Engine.syscallNumber entry.context = Engine.syscallNumber call.entry.context :=
  (connect_blocked_wait call vsock ran blocked).number

open LinuxUser.Syscalls.Pipe

/-- A handler cannot produce a successful blocked outcome. -/
def NeverBlocks (body : SysM Outcome) : Prop :=
  ∀ {ctx last : Context}, body.run ctx ≠ .ok (.blocked,last)

theorem NeverBlocks.bind {α} {a : SysM α} {f : α → SysM Outcome}
    (tail : ∀ x, NeverBlocks (f x)) : NeverBlocks (a >>= f) := by
  intro ctx last ran
  obtain ⟨x,_,_,done⟩ := run_bind_ok ran
  exact tail x done

theorem NeverBlocks.returns (v : BitVec 64) : NeverBlocks (pure (.returns v)) := by rintro _ _ ⟨⟩
theorem NeverBlocks.throws (err : Stop) : NeverBlocks (throw err) := by rintro _ _ ⟨⟩
theorem NeverBlocks.ite (c : Prop) [Decidable c] (a b : SysM Outcome) (l : NeverBlocks a)
    (r : NeverBlocks b) : NeverBlocks (if c then a else b) := by split <;> assumption

theorem NeverBlocks.elim {body : SysM Outcome} {ctx last : Context} {goal : Prop}
    (never : NeverBlocks body) (ran : body.run ctx = .ok (.blocked, last)) : goal :=
  False.elim (never ran)

theorem NeverBlocks.map_returns (body : SysM (BitVec 64)) : NeverBlocks (Outcome.returns <$> body) := by
  intro ctx last ran
  rw [StateT.run_map] at ran
  cases result : body.run ctx with
  | error stop => rw [result] at ran; cases ran
  | ok pair => obtain ⟨v, mid⟩ := pair; rw [result] at ran; cases ran

private def Parks (allowSend : Bool) (op : SysM Outcome) : Prop :=
  ∀ {e ctx last}, Holds allowSend e ctx.kernel → op.run ctx = .ok (.blocked,last) → Holds allowSend e last.kernel

private theorem impossible {op} (no : NeverBlocks op) : Parks allowSend op := fun _ ran => False.elim (no ran)
private theorem prefixKeeps {α} {a : SysM α} {f : α → SysM Outcome} (first : Keeps allowSend a)
    (next : ∀ x, Parks allowSend (f x)) : Parks allowSend (a >>= f) := by
  intro e ctx last h ran
  obtain ⟨x,mid,left,right⟩ := run_bind_ok ran
  exact next x (first h left) right
private theorem parksIf (c : Prop) [Decidable c] (a b : SysM Outcome) (l : Parks allowSend a)
    (r : Parks allowSend b) : Parks allowSend (if c then a else b) := by split <;> assumption

private theorem lookup (id) : Keeps allowSend ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.pipeOf) id) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.pipeOf))))
  repeat' entry_step

macro "nonblocking_step" : tactic => `(tactic| (try simp only [Bool.false_eq_true,ite_false,ite_true,pure_bind]) <;>
  (try dsimp only) <;> first
  | with_reducible apply NeverBlocks.returns | with_reducible apply NeverBlocks.throws
  | with_reducible apply NeverBlocks.map_returns | with_reducible apply NeverBlocks.ite
  | with_reducible refine NeverBlocks.bind (fun _ => ?_) | split)
local macro "park_step" : tactic => `(tactic| (try simp only [Bool.false_eq_true,ite_false,ite_true,pure_bind]) <;>
  (try dsimp only) <;> first
  | with_reducible apply parksIf
  | (apply impossible; solve | repeat' nonblocking_step)
  | (intro e ctx last h ran; exact blocking _ (fun _ eq => by cases eq) h ran)
  | with_reducible refine prefixKeeps (lookup _) (fun _ => ?_)
  | with_reducible refine prefixKeeps getState (fun _ => ?_) | split)

private theorem readPass (file opened id buffers count first) :
    Parks allowSend ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.readPass) file opened id buffers count first) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.readPass))))
  repeat' park_step
  all_goals rintro _ _ _ _ ⟨⟩

theorem pipe_read_blocked_wait {ctx last : Context} {e} (file opened id addr count)
    (selected : ctx.kernel.current = some pid1) (found : ∃ t, ctx.kernel.task? pid1 = some t ∧ t.phase = .syscall e)
    (ran : (LinuxUser.Syscalls.Pipe.read file opened id addr count).run ctx = .ok (.blocked,last)) :
    NonSendEntry e last.kernel := by
  have iter (file opened id buffers count) :
      Parks false ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.readIterator) file opened id buffers count) := by
    run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
      `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.readIterator))))
    repeat' first | with_reducible apply readPass | park_step
  obtain ⟨t,lookup,phase⟩ := found
  exact nonSend_of_holds (iter _ _ _ _ _ ⟨selected, t, lookup, .inl phase⟩ ran)

private theorem task : Keeps allowSend getCurrentTask := by unfold getCurrentTask; repeat' entry_step

private theorem listLoop {α β} (items : List α) (initial : β) (f : α → β → SysM (ForInStep β))
    (body : ∀ a b, Keeps allowSend (f a b)) : Keeps allowSend (forIn items initial f) := by
  induction items generalizing initial with
  | nil => simp only [List.forIn_nil]; apply ret
  | cons a xs ih =>
    rw [List.forIn_cons]
    apply seq (body a initial)
    rintro (b | b)
    · apply ret
    · apply ih

private theorem branch_action {α : Type} (c : Prop) [Decidable c] (yes no : SysM α)
    (a : Keeps allowSend yes) (b : Keeps allowSend no) : Keeps allowSend (if c then yes else no) := by
  split <;> assumption

open LinuxUser.Syscalls.Socket.Message

private def AtEntry (allowSend : Bool) (e : SyscallEntry) {α} (a : SysM α) : Prop :=
  ∀ {ctx last v}, Holds allowSend e ctx.kernel → a.run ctx = .ok (v,last) → Holds allowSend e last.kernel

private theorem fixedSeq {e α β} {a : SysM α} {f : α → SysM β}
    (first : AtEntry allowSend e a) (next : ∀ x, AtEntry allowSend e (f x)) : AtEntry allowSend e (a >>= f) := by
  intro ctx last v prior ran
  obtain ⟨x,mid,left,right⟩ := run_bind_ok ran
  exact next x (first prior left) right

private theorem fixedGet {e α} {f : Context → SysM α}
    (next : ∀ c, Holds allowSend e c.kernel → AtEntry allowSend e (f c)) : AtEntry allowSend e (get >>= f) := by
  intro ctx last v prior ran
  exact next ctx prior prior (by simpa only [StateT.run_bind,StateT.run_get,pure_bind] using ran)

private theorem fixed {e α} {op : SysM α} (ok : Keeps allowSend op) : AtEntry allowSend e op := fun h ran => ok h ran

/-- `writeUserBytesEnd` changes the kernel only by `copyToUser`. -/
private theorem copyEnd (addr bytes n full) : Keeps allowSend (writeUserBytesEnd addr bytes n full) := by
  have short (n reachable) : Keeps allowSend (checkShortCopyFault n reachable) := by unfold checkShortCopyFault; repeat' entry_step
  have store {e k u addr bytes} (copied : k.copyToUser addr bytes = some u) (prior : Holds allowSend e k) :
      AtEntry allowSend e (setKernel u) := by
    rintro _ _ _ _ ⟨⟩
    obtain ⟨same,_⟩ := copyToUser_frame copied
    obtain ⟨cur,t,found,ph⟩ := prior
    exact ⟨same.current.trans cur,t,by simpa only [KernelData.task?,same.tasks] using found,ph⟩
  intro e
  change AtEntry allowSend e _
  unfold writeUserBytesEnd
  repeat' (try dsimp only) <;> first
    | (apply store <;> assumption)
    | with_reducible apply fixed (ret _) | with_reducible apply fixed (stop _)
    | with_reducible apply fixed (access ..) | with_reducible exact fixed space
    | with_reducible apply fixed (short ..)
    | with_reducible refine fixedGet (fun _ prior => ?_)
    | with_reducible refine fixedSeq ?_ (fun _ => ?_)
    | split

private theorem vsockHeld (fd) : Keeps allowSend ((privconst% LinuxUser.Syscalls.Socket.Vsock
    LinuxUser.Syscalls.Socket.Vsock.held) fd) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Socket.Vsock `LinuxUser.Syscalls.Socket.Vsock.held))))
  unfold heldSocket
  repeat' entry_step
  all_goals rintro _ _ _ _ _ ⟨⟩

private theorem waitFor (iter wait)
    (safe : ∀ it, wait = .send it → allowSend = true) : Keeps allowSend ((privconst% LinuxUser.Syscalls.Socket.Vsock
    LinuxUser.Syscalls.Socket.Vsock.waitFor) iter wait) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Socket.Vsock `LinuxUser.Syscalls.Socket.Vsock.waitFor))))
  repeat' first | with_reducible exact blocking _ (fun it eq => safe it (by simpa using eq)) | with_reducible exact task | entry_step

private theorem vsockSet (id st) : Keeps allowSend ((privconst% LinuxUser.Syscalls.Socket.Vsock
    LinuxUser.Syscalls.Socket.Vsock.setState) id st) := by rintro _ _ _ _ h ⟨⟩; exact h

private theorem count : Keeps allowSend readCount := by
  unfold readCount
  repeat' entry_step

/-- `scatterWithCount` takes the reply's copied count as an argument. -/
private theorem scatter (buffers bytes n) : Keeps allowSend (scatterWithCount buffers bytes n) := by
  unfold scatterWithCount
  repeat' first | with_reducible apply copyEnd | with_reducible refine listLoop _ _ _ (fun _ _ => ?_) | entry_step

private theorem receive (iter resuming) : Keeps allowSend (Vsock.receive iter resuming) := by
  unfold Vsock.receive
  repeat' first | with_reducible apply vsockHeld | with_reducible apply vsockSet | with_reducible exact waitFor _ _ (fun _ eq => by cases eq)
                | with_reducible exact count | with_reducible apply scatter
                | with_reducible refine listLoop _ _ _ (fun _ _ => ?_) | entry_step

private theorem held_kind (file : OpenFileId) {ctx last : Context} {id sock}
    (site : OnlyVsockSockets ctx.kernel) (got : (heldSocket file).run ctx = .ok ((id,sock),last)) :
    last = ctx ∧ VsockProtocol sock := by
  unfold heldSocket at got
  simp only [StateT.run_bind,StateT.run_get,pure_bind,StateT.run_pure] at got
  repeat' (split at got <;> try simp only [StateT.run_bind,StateT.run_get,pure_bind,StateT.run_pure] at got)
  all_goals first | contradiction | (cases got; exact ⟨rfl,site _ _ (by assumption)⟩)

private theorem transferReceive (iter addressed) : OnVsock allowSend (Transfer.receive iter addressed) := by
  intro ctx last v prior e h ran
  unfold Transfer.receive at ran
  obtain ⟨⟨id,sock⟩,mid,held,rest⟩ := run_bind_ok ran
  obtain ⟨rfl,st,kind⟩ := held_kind _ prior held
  simp only [kind] at rest
  suffices keep : Keeps allowSend _ from keep h rest
  repeat' first | with_reducible apply receive | with_reducible apply errors | with_reducible apply branch_action
                | entry_step

/-- VSOCK receives may reblock, retaining their entry with a receive wait. -/
theorem vsock_receive_blocked_wait {ctx last : Context} {e} (iter addressed)
    (sockets : OnlyVsockSockets ctx.kernel) (selected : ctx.kernel.current = some pid1)
    (found : ∃ t, ctx.kernel.task? pid1 = some t ∧ t.phase = .syscall e)
    (ran : (Transfer.receive iter addressed).run ctx = .ok (.blocked, last)) :
    NonSendEntry e last.kernel := by
  obtain ⟨t, was, phase⟩ := found
  exact nonSend_of_holds (transferReceive _ _ sockets ⟨selected, t, was, .inl phase⟩ ran)

private theorem tkillNever (tid t sig code) : NeverBlocks (Tkill.send tid t sig code) := by
  have exits : NeverBlocks (pure .exits) := by rintro _ _ ⟨⟩
  unfold Tkill.send SendSignal.killCaller Exit.fatal
  repeat' first | with_reducible exact exits | nonblocking_step

private theorem brokenNever (n flags) : NeverBlocks (Stream.brokenPipe n flags) := by
  have guard {a : SysM Outcome} {f : Outcome → SysM Outcome} (no : NeverBlocks a)
      (tail : ∀ v, v ≠ .blocked → NeverBlocks (f v)) : NeverBlocks (a >>= f) := by
    intro ctx last ran
    obtain ⟨v,mid,left,right⟩ := run_bind_ok ran
    exact tail v (fun eq => by subst v; exact no left) right
  unfold Stream.brokenPipe
  repeat' first
    | with_reducible refine guard (tkillNever ..) (fun v ne => ?_)
    | (intro ctx last h; cases h; contradiction)
    | nonblocking_step
  all_goals exact NeverBlocks.returns _

end BlockEntry
theorem ok_bind_step {α β : Type} (a : α) (f : α → Except Stop β) :
    (Except.ok a >>= f) = f a := rfl

open LinuxUser.Syscalls.Files
def PipeDescriptorAt (write : Bool) (fd : Nat) (k : KernelData) : Prop :=
  ∃ (table : FileTable) (d : DescriptorContext k table) (id : PipeId),
    k.currentFileTable? = some table ∧ fd = d.descriptor ∧ d.openFile.target = .pipe id ∧
      (if write then d.openFile.Writable ∧ k.pipeHasReader id = true else d.openFile.Readable)

theorem pipe_site_grow (write fd k id start count perms kind) (site : PipeDescriptorAt write fd k) :
    PipeDescriptorAt write fd (StackGrowth.grow k id start count perms kind) := by
  obtain ⟨table,⟨n,entry,file,seen,opened⟩,pipe,files,num,target,rights⟩ := site
  unfold StackGrowth.grow
  split <;> exact ⟨table,⟨n,entry,file,seen,opened⟩,pipe,files,num,target,rights⟩

open LinuxUser.Syscalls.Files in
theorem write_pipe_handler_apply (ctx : Context) {table space} (d : DescriptorContext ctx.kernel table)
    (args : Write.Arguments) (fd : args.descriptor.toNat = d.descriptor)
    (files : ctx.kernel.currentFileTable? = some table)
    (mapped : ctx.kernel.currentSpace? = some space) {id : PipeId}
    (pipe : d.openFile.target = .pipe id) (writable : d.openFile.Writable)
    (reader : ctx.kernel.pipeHasReader id = true)
    (post : Outcome → Context → Prop) (fault : post (.returns Errno.EFAULT.result) ctx)
    (pipeResult : ∀ file opened id addr count {v last}, ctx.kernel.pipeHasReader id = true →
      (LinuxUser.Syscalls.Pipe.write file opened id addr count).run ctx = .ok (v,last) → post v last)
    {v last} (ran : (Write.execute args).run ctx = .ok (v,last)) : post v last := by
  have tables : getFileTable.run ctx = .ok (table,ctx) := by simp [getFileTable,StateT.run_bind,files]; rfl
  have spaces : getAddressSpace.run ctx = .ok (space,ctx) := by simp [getAddressSpace,StateT.run_bind,mapped]; rfl
  have lookup : (descriptorContext? ctx.kernel table d.descriptor).run ctx = .ok (some d,ctx) := by
    cases d with
    | mk n entry opened fdFound fileFound => exact LinuxUserProofs.VM.descriptorContext_run _ _ n entry opened ctx fdFound fileFound
  by_cases range : AddressSpace.isUserRange args.buffer.toNat args.count.toNat = true
  · have checked : (checkWrite "write" d args.buffer.toNat args.count.toNat).run ctx =
        .ok (.ok ⟨⟨writable⟩,range⟩,ctx) := by simp [checkWrite,OpenFile.writable?,writable,transferSupport,pipe,range]; rfl
    simp only [Write.execute,StateT.run_bind,StateT.run_get,pure_bind,tables,ok_bind_step,spaces,
      fd,lookup,checked,FileOperations.write] at ran
    split at ran <;> simp_all only [reduceCtorEq]
    rename_i targetId targetEq
    have eq : targetId = id := OpenTarget.pipe.inj pipe
    subst targetId
    exact pipeResult _ _ _ _ _ reader ran
  · have denied : (checkWrite "write" d args.buffer.toNat args.count.toNat).run ctx =
        .ok (.error Errno.EFAULT.result,ctx) := by simp [checkWrite,OpenFile.writable?,writable,transferSupport,pipe,range]; rfl
    simp only [Write.execute,StateT.run_bind,StateT.run_get,pure_bind,tables,ok_bind_step,spaces,
      fd,lookup,denied] at ran
    cases ran; exact fault

end ProvableZdr.Gate.Proof
