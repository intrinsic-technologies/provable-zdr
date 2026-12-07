import ProvableZdr.Gate.Proof.MachineWaits
import ProvableZdr.Gate.Proof.Machine.ChildCensus
import ProvableZdr.Gate.Proof.Machine.VsockSendProtocols
import ProvableZdr.Gate.LinuxLemmas.ResumeCurrent

/-! # The resume decision for the child fields

`Syscalls.resume tid` makes the blocked task current with the entry it saved, runs one step of its
wait, parks or re-blocks it, restores the selection and releases the descriptions the wait held.
The wait kinds a reached task holds are the pipe transfers, the AF_VSOCK waits, `wait4`, `pause`
and sleeps. The process invariant carries this restriction in `Procs.Facts.waits`. -/

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls

namespace Resume
open Walk Transfers

private theorem getPipe (file : OpenFileId) : Action
    ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.getPipe) file) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.getPipe))))
  repeat' walk_step

theorem pipeResumeRead {origin : KernelData} (file : OpenFileId) (buffers : List UserBuffer)
    (count : Nat) : Ends origin (Pipe.resumeRead file buffers count) := by
  unfold Pipe.resumeRead
  repeat' first
    | with_reducible exact Ends.of_yields (readPass ..)
    | with_reducible apply From.of_action (getPipe _)
    | ends_step
    | from_step

theorem pipeInterruptRead {origin : KernelData} (file : OpenFileId) :
    Ends origin (Pipe.interruptRead file) := by
  unfold Pipe.interruptRead
  repeat' first
    | with_reducible apply From.of_action (getPipe _)
    | with_reducible apply From.of_action (pipeOf _)
    | ends_step
    | from_step

theorem pipeResumeWrite {origin : KernelData} (ready : Files.DeliveryReady origin)
    (file : OpenFileId) (buffers : List UserBuffer) (count written : Nat) :
    Ends origin (Pipe.resumeWrite file buffers count written) := by
  unfold Pipe.resumeWrite
  repeat' first
    | with_reducible exact writePass ready ..
    | with_reducible apply From.of_action (getPipe _)
    | ends_step
    | from_step

theorem pipeInterruptWrite {origin : KernelData} (file : OpenFileId) (written : Nat) :
    Ends origin (Pipe.interruptWrite file written) := by
  unfold Pipe.interruptWrite
  repeat' first
    | with_reducible apply From.of_action (getPipe _)
    | with_reducible apply From.of_action (pipeOf _)
    | with_reducible apply From.of_action (notifyAfterWrite ..)
    | ends_step
    | from_step

theorem vsockResumeConnect {origin : KernelData} (file : OpenFileId) (interrupt : Bool) :
    Ends origin (Socket.Vsock.resumeConnect file interrupt) := by
  unfold Socket.Vsock.resumeConnect
  repeat' first
    | with_reducible apply From.of_action (vsockHeld _)
    | with_reducible apply From.of_action (takeError _)
    | with_reducible apply From.of_action (Handlers.vsockSetState ..)
    | ends_step
    | from_step

theorem vsockResumeTransfer {origin : KernelData} (ready : Files.DeliveryReady origin)
    (iter : SocketTransfer) (sending interrupt : Bool) :
    Ends origin (Socket.Vsock.resumeTransfer iter sending interrupt) := by
  unfold Socket.Vsock.resumeTransfer Socket.Stream.stopped
  repeat' first
    | with_reducible exact vsockSend ready ..
    | with_reducible exact Ends.of_yields (vsockReceive ..)
    | with_reducible apply From.of_action (vsockHeld _)
    | ends_step
    | from_step

private theorem discarded {α : Type} {op : SysM α} (action : Action op) : Action (discard op) := by
  intro ctx last v ran
  have mapped : ((fun _ => ()) <$> op).run ctx = .ok (v, last) := ran
  rw [StateT.run_map] at mapped
  cases inner : op.run ctx with
  | error stop => rw [inner] at mapped; cases mapped
  | ok pair =>
    obtain ⟨x, mid⟩ := pair
    rw [inner] at mapped
    cases mapped
    exact action inner

theorem sleepResume {origin : KernelData} (sleep : Sleep) :
    Ends origin (Time.Nanosleep.resume sleep) := by
  unfold Time.Nanosleep.resume Time.readExpiry Time.readAtOrAfter
  repeat' first
    | with_reducible refine From.of_action (discarded ?_)
    | with_reducible apply Walk.time
    | ends_step
    | from_step
    | walk_step

theorem sleepInterrupt {origin : KernelData} (sleep : Sleep) :
    Ends origin (Time.Nanosleep.interrupt sleep) := by
  unfold Time.Nanosleep.interrupt
  repeat' first
    | with_reducible apply From.of_action (Walk.time _)
    | with_reducible apply From.of_action (Walk.write ..)
    | ends_step
    | from_step

private theorem next_of_ite {c : Prop} [Decidable c] {x : Step.Result} {u : KernelState}
    {es : List Event} (h : (if c then Step.Result.reject else x) = .next u es) : x = .next u es := by
  split at h
  · contradiction
  · exact h

/-- An accepted resume decision ran `Syscalls.resume` and installed its kernel. -/
theorem resume_cases {s u : KernelState} {tid : Tid} {answers es}
    (step : Engine.step P s (.resume tid answers) = .next u es) :
    ∃ result, Syscalls.run s.external answers (Syscalls.resume tid) (Engine.cpuInfo P) =
      .ok result ∧ u = {s with external := result.kernel} := by
  simp only [Engine.step] at step
  split at step
  · contradiction
  have step := next_of_ite step
  have step := next_of_ite step
  cases ran : Syscalls.run s.external answers (Syscalls.resume tid) (Engine.cpuInfo P) with
  | error stop =>
    rw [ran] at step
    cases stop <;> contradiction
  | ok result =>
    rw [ran] at step
    simp only [Rseq.guardTransition] at step
    split at step
    · cases step
      exact ⟨result, rfl, rfl⟩
    · contradiction

/-- A value-returning body run outside the catalog (`Syscalls.run`), on a run in hand. -/
theorem run_value {k : KernelData} {answers cpu result} {body : SysM (BitVec 64)}
    (done : Syscalls.run k answers body cpu = .ok result) :
    ∃ v last, body.run { kernel := k, answers := answers, cpu := cpu } = .ok (v, last) ∧
      result.kernel = last.kernel := by
  unfold Syscalls.run runOutcome at done
  cases eq : (Outcome.returns <$> body).run { kernel := k, answers := answers, cpu := cpu } with
  | error stop => rw [eq] at done; cases done
  | ok pair =>
    obtain ⟨out, ctx⟩ := pair
    rw [eq] at done
    have kernel : result.kernel = ctx.kernel := by
      rw [show ∀ (x : Outcome × Context) (f : Outcome × Context → Except Stop Result),
        (Except.ok x >>= f) = f x from fun _ _ => rfl] at done
      dsimp only at done
      split at done
      · first
          | cases done
          | simp [throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at done
      · cases done; rfl
    rw [StateT.run_map] at eq
    cases inner : body.run { kernel := k, answers := answers, cpu := cpu } with
    | error stop => rw [inner] at eq; cases eq
    | ok pair =>
      obtain ⟨v, mid⟩ := pair
      rw [inner] at eq
      cases eq
      exact ⟨v, mid, rfl, kernel⟩

theorem Reads.loop {α β : Type} (items : List α) (init : β) (f : α → β → SysM (ForInStep β))
    (each : ∀ x b, Reads (f x b)) : Reads (forIn items init f) := by
  induction items generalizing init with
  | nil => exact Reads.ret init
  | cons x xs ih =>
    rw [List.forIn_cons]
    refine Reads.bind (each x init) (fun step => ?_)
    cases step with
    | done b => exact Reads.ret b
    | yield b => exact ih b

/-- The driver sweep touches no task. -/
theorem Quiets.driver (space : AddressSpaceId) : Quiets (Driver.releaseUnheld space) := by
  apply QuietFrom.quiets
  intro k
  unfold Driver.releaseUnheld Kvm.releaseUnheld
  refine QuietFrom.getContext _ (fun ctx saved => ?_)
  refine QuietFrom.seq (QuietFrom.of_reads (Reads.loop _ _ _ (fun id acc => ?_)))
    (fun failed => QuietFrom.set (saved.trans (Quiet.releaseKvm ..)))
  unfold Kvm.ApicSlotDeletion.read
  repeat' first | with_reducible exact Reads.succeeds _ | reads_step

/-! ## Releasing what the wait held -/

/-- The final release of a description that is not a socket. -/
theorem releasePlain {k u : KernelData} {file : OpenFileId} {es : List Event}
    (_plain : ∀ f, k.openFiles.openFiles.get? file = some f → ∀ id, f.target ≠ .socket id)
    (run : k.releaseOpenFileCheckedE file = .ok (u, es)) : Quiet k u := by
  obtain ⟨-, rfl, -⟩ := KernelData.releaseOpenFileCheckedE_ok run
  exact Quiet.releaseOpenFile_quiet k file

/-- The descriptions a wait releases: sockets only in a kernel whose sockets are AF_VSOCK. -/
def ReleaseOk (files : List OpenFileId) (k : KernelData) : Prop :=
  OnlyVsockSockets k ∨
    ∀ file ∈ files, ∀ f, k.openFiles.openFiles.get? file = some f → ∀ id, f.target ≠ .socket id

theorem releaseMany {files : List OpenFileId} {k u : KernelData} {es : List Event}
    (_ok : ReleaseOk files k) (run : k.releaseOpenFilesChecked files = .ok (u, es)) : Quiet k u := by
  obtain ⟨fold, -⟩ := KernelData.releaseOpenFilesChecked_ok run
  exact KernelData.releaseFold_trans Quiet (.refl _)
    (fun g file r _ => r.trans (Quiet.releaseOpenFile_quiet g file)) fold

private theorem getPipe_run {file : OpenFileId} {ctx mid : Context} {opened : OpenFile}
    {id : PipeId}
    (ran : ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.getPipe) file).run ctx =
      .ok ((opened, id), mid)) :
    ctx.kernel.openFiles.openFiles.get? file = some opened ∧ opened.target = .pipe id := by
  revert ran
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.getPipe))))
  intro ran
  have tail := run_get_bind ran
  clear ran
  try dsimp only at tail
  split at tail
  · rename_i held present
    split at tail
    · rename_i pipe tested
      cases tail
      refine ⟨present, ?_⟩
      cases target : opened.target <;> simp [OpenTarget.testPipe, target] at tested
      rw [tested]
    · cases tail
    · cases tail
  · cases tail

/-- The descriptions the wait holds can be released after `body`: sockets only among AF_VSOCK
sockets. -/
def LicensedFrom (source : KernelData → Prop) (wait : Wait) (body : SysM Outcome) : Prop :=
  ∀ {c l : Context} {out : Outcome}, source c.kernel → Handled c.kernel l.kernel →
    body.run c = .ok (out, l) → ReleaseOk wait.references l.kernel

/-- A step of a pipe wait starts by finding the pipe end the wait holds. -/
private theorem pipeLicense {source : KernelData → Prop} {wait : Wait} {file : OpenFileId} {body : SysM Outcome}
    {f : OpenFile × PipeId → SysM Outcome}
    (shape : body = (privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.getPipe) file >>= f)
    (refs : wait.references = [file]) : LicensedFrom source wait body := by
  intro c l out _ handled ran
  right
  intro other member held got id target
  rw [refs] at member
  obtain rfl : other = file := by simpa using member
  subst shape
  obtain ⟨⟨opened, pipe⟩, mid, lookup, _⟩ := run_bind_ok ran
  obtain ⟨present, kind⟩ := getPipe_run lookup
  obtain ⟨before, was, _, kept⟩ := handled.replied.files.opened other held got
  obtain rfl : opened = before := Option.some.inj (present.symm.trans was)
  rw [kind] at kept
  rcases kept with same | ⟨_, _, _, bad⟩ | ⟨_, _, _, bad⟩ | ⟨_, _, _, bad⟩
  · rw [same] at target; cases target
  · cases bad
  · cases bad
  · cases bad

private theorem noLicense {source : KernelData → Prop} {wait : Wait} (body : SysM Outcome) (refs : wait.references = []) :
    LicensedFrom source wait body := by
  intro c l out _ _ _
  right
  intro other member
  rw [refs] at member
  cases member

private theorem vsockLicense {source : KernelData → Prop} {wait : Wait} {body : SysM Outcome}
    (families : ∀ {k}, source k → OnlyVsockSockets k)
    (protocols : Files.PreservesProtocols body) : LicensedFrom source wait body :=
  fun old _ ran => .inl (protocols (families old) ran)

/-- The interrupt and retry operations available to a blocked task. -/
private def OperationsFrom (source : KernelData → Prop) (origin : KernelData) (tid : Tid)
    (task : Task) (entry : SyscallEntry) (wait : Wait) : Prop :=
  (∀ body, (waitOperations tid task entry wait).interrupt = some body →
      Ends origin body ∧ LicensedFrom source wait body) ∧
    ((∃ body, (waitOperations tid task entry wait).resume = .signalOnly body ∧
        Ends origin body ∧ LicensedFrom source wait body) ∨
      ∃ step, (waitOperations tid task entry wait).resume = .asCurrent step ∧
        Ends origin step ∧ LicensedFrom source wait step)

private theorem operationsFrom {source : KernelData → Prop} {origin : KernelData}
    (ready : Files.DeliveryReady origin) (tid : Tid) (task : Task) (entry : SyscallEntry)
    {wait : Wait} (gate : GateWait wait) (families : ∀ {k}, source k → OnlyVsockSockets k)
    (send : ∀ iter interrupt, LicensedFrom source (.socket (.vsock (.send iter)))
      (Socket.Vsock.resumeTransfer iter true interrupt)) :
    OperationsFrom source origin tid task entry wait := by
  cases wait <;> try exact False.elim gate
  case pipeRead file buffer count =>
    exact ⟨fun body eq => by cases eq; exact ⟨pipeInterruptRead _, pipeLicense rfl rfl⟩,
      .inr ⟨_, rfl, pipeResumeRead _ _ _, pipeLicense rfl rfl⟩⟩
  case pipeWrite file buffer count written =>
    exact ⟨fun body eq => by cases eq; exact ⟨pipeInterruptWrite _ _, pipeLicense rfl rfl⟩,
      .inr ⟨_, rfl, pipeResumeWrite ready _ _ _ _, pipeLicense rfl rfl⟩⟩
  case pipeReadv file buffers count =>
    exact ⟨fun body eq => by cases eq; exact ⟨pipeInterruptRead _, pipeLicense rfl rfl⟩,
      .inr ⟨_, rfl, pipeResumeRead _ _ _, pipeLicense rfl rfl⟩⟩
  case pipeWritev file buffers count written =>
    exact ⟨fun body eq => by cases eq; exact ⟨pipeInterruptWrite _ _, pipeLicense rfl rfl⟩,
      .inr ⟨_, rfl, pipeResumeWrite ready _ _ _ _, pipeLicense rfl rfl⟩⟩
  case child target status usage =>
    exact ⟨fun body eq => by cases eq; exact ⟨Ends.returns _, noLicense _ rfl⟩,
      .inr ⟨_, rfl, Ends.of_yields (Handlers.doWait _ _ _ _), noLicense _ rfl⟩⟩
  case pause =>
    exact ⟨fun body eq => (by cases eq), .inl ⟨_, rfl, Ends.returns _, noLicense _ rfl⟩⟩
  case sleep sleep =>
    exact ⟨fun body eq => by cases eq; exact ⟨sleepInterrupt _, noLicense _ rfl⟩,
      .inr ⟨_, rfl, sleepResume _, noLicense _ rfl⟩⟩
  case socket wait =>
    cases wait <;> try exact False.elim gate
    rename_i wait
    cases wait
    · exact ⟨fun body eq => by
          cases eq
          exact ⟨vsockResumeConnect _ _, vsockLicense families (Files.vsock_resume_connect_protocols _ _)⟩,
        .inr ⟨_, rfl, vsockResumeConnect _ _,
          vsockLicense families (Files.vsock_resume_connect_protocols _ _)⟩⟩
    · exact ⟨fun body eq => by
          cases eq
          exact ⟨vsockResumeTransfer ready _ _ _, send _ _⟩,
        .inr ⟨_, rfl, vsockResumeTransfer ready _ _ _, send _ _⟩⟩
    · exact ⟨fun body eq => by
          cases eq
          exact ⟨vsockResumeTransfer ready _ _ _,
            vsockLicense families (Files.vsock_resume_receive_protocols _ _)⟩,
        .inr ⟨_, rfl, vsockResumeTransfer ready _ _ _,
          vsockLicense families (Files.vsock_resume_receive_protocols _ _)⟩⟩

private theorem operationsReady {origin : KernelData} (ready : Files.DeliveryReady origin) (tid : Tid)
    (task : Task) (entry : SyscallEntry) {wait : Wait} (gate : GateWait wait) :
    OperationsFrom (fun k => Files.DeliveryReady k ∧ OnlyVsockSockets k) origin tid task entry wait :=
  operationsFrom ready tid task entry gate And.right (fun iter interrupt => by
    intro c l out prior _ ran
    exact .inl ((ReadyProtocols.resumeSend iter interrupt) prior.1 prior.2 ran).2)

/-! ## What one resume step leaves -/

/-- The kernel after a resume step of task `tid`, which was blocked on `entry` with task `task`:
every other task is framed as by `ChildKept`, and `tid` keeps its address space and descriptor
table and waits, if it waits, on `entry`. -/
structure Resumed (k u : KernelData) (tid : Tid) (task : Task) (entry : SyscallEntry) : Prop where
  exe : ∀ id, (u.space? id).bind (·.executable) = (k.space? id).bind (·.executable)
  tables : TablesKept k u
  files : FilesKept k u
  current : ∀ t, u.current = some t → k.current = some t
  others : ∀ t new, t ≠ tid → u.task? t = some new → ∃ old, k.task? t = some old ∧ TaskKeeps old new
  self : ∀ new, u.task? tid = some new → new.space = task.space ∧
    new.fileTable = task.fileTable ∧ (∀ e, ChildWaiting new.phase e → e = entry) ∧
    (task.rseq = none → new.rseq = none)
  ready : ReadyKept k u
  tasks : HandlerTasks k u
  saved : ∀ {wait}, task.phase = .blocked entry wait →
    (tid = pid1 → task.signalPending = false ∧ (Engine.syscallNumber entry.context).toNat ≠ 57) →
    Coverage.Pid1Kept k u

theorem Resumed.quiet {k u v : KernelData} {tid : Tid} {task : Task} {entry : SyscallEntry}
    (made : Resumed k u tid task entry) (quiet : Quiet u v) : Resumed k v tid task entry := by
  have lookup (t : Tid) : v.task? t = u.task? t := by simp only [KernelData.task?, quiet.tasks]
  refine ⟨fun id => (quiet.exe id).trans (made.exe id), made.tables.trans (.of_eq quiet.tables),
    made.files.trans quiet.files, fun t selected => made.current t (quiet.current ▸ selected),
    fun t new ne got => made.others t new ne (lookup t ▸ got),
    fun new got => made.self new (lookup tid ▸ got),
    fun ready => (Handled.of_quiet quiet).ready (made.ready ready),
    made.tasks.trans (.same quiet.tasks),
    fun phase safe => (made.saved phase safe).trans (.of_tasks quiet.tasks)⟩

theorem Resumed.after_quiet {k g u : KernelData} {tid : Tid} {task : Task} {entry : SyscallEntry}
    (quiet : Quiet k g) (made : Resumed g u tid task entry) : Resumed k u tid task entry := by
  have lookup (t : Tid) : g.task? t = k.task? t := by simp only [KernelData.task?, quiet.tasks]
  refine ⟨fun id => (made.exe id).trans (quiet.exe id), (TablesKept.of_eq quiet.tables).trans made.tables,
    quiet.files.trans made.files, fun t selected => quiet.current ▸ made.current t selected,
    fun t new ne got => ?_, made.self,
    fun ready => made.ready ((Handled.of_quiet quiet).ready ready),
    (HandlerTasks.same quiet.tasks).trans made.tasks,
    fun phase safe => (Coverage.Pid1Kept.of_tasks quiet.tasks).trans (made.saved phase safe)⟩
  obtain ⟨old, was, keeps⟩ := made.others t new ne got
  exact ⟨old, lookup t ▸ was, keeps⟩

/-- The fields after a resume step of a task blocked on `entry`. -/
theorem Fields.resumed {s : KernelState} {k u : KernelData} {tid : Tid} {task : Task}
    {entry : SyscallEntry} {wait : Wait} (fields : Fields s k) (found : k.task? tid = some task)
    (phase : task.phase = .blocked entry wait) (idle : k.current ≠ some tid)
    (made : Resumed k u tid task entry) : Fields s u := by
  have exe {t : Tid} {new old : Task} (got : u.task? t = some new) (was : k.task? t = some old)
      (space : new.space = old.space) :
      childExecutable {s with external := u} t = childExecutable {s with external := k} t :=
    childExecutable_of_task (s := {s with external := k}) (u := {s with external := u})
      made.exe got was space
  have initKept : ∀ new, u.task? pid1 = some new →
      childExecutable {s with external := u} pid1 = some 3 := by
    refine fields.gate.init_of_task (s := {s with external := k}) (u := {s with external := u})
      (fun new got => ?_)
    by_cases same : pid1 = tid
    · subst same
      exact ⟨task, found, exe got found (made.self new got).1⟩
    · obtain ⟨old, wasTask, keeps⟩ := made.others pid1 new same got
      exact ⟨old, wasTask, exe got wasTask keeps.1⟩
  refine ⟨⟨?_, ?_, initKept, made.files.execs fields.gate.noExec⟩, ?_, ?_, made.ready fields.ready⟩
  · intro t kid ref gate
    obtain ⟨selected, got, pending⟩ := pendingSyscall_lookup ref
    have was := made.current t selected
    have ne : t ≠ tid := fun same => idle (same ▸ was)
    obtain ⟨old, wasTask, keeps⟩ := made.others t ref.task ne got
    rw [exe got wasTask keeps.1] at gate
    obtain ⟨prior, _, _, same⟩ := pendingSyscall?_of (k := k) was wasTask (keeps.2.2.1 _ pending)
    exact same ▸ fields.gate.pending t kid prior gate
  · intro t new e kid got waits gate
    by_cases same : t = tid
    · subst same
      obtain ⟨space, _, only, _⟩ := made.self new got
      obtain rfl := only e waits
      rw [exe got found space] at gate
      exact fields.gate.waiting t task e kid found (.inl ⟨wait, phase⟩) gate
    · obtain ⟨old, wasTask, keeps⟩ := made.others t new same got
      rw [exe got wasTask keeps.1] at gate
      exact fields.gate.waiting t old e kid wasTask (keeps.2.2.2.1 e waits) gate
  · refine fields.fds.of_tasks (u := {s with external := u}) made.exe made.tables made.files
      (fun t new got => ?_)
    by_cases same : t = tid
    · subst same
      obtain ⟨space, table, _, _⟩ := made.self new got
      exact ⟨task, found, space, table⟩
    · obtain ⟨old, wasTask, keeps⟩ := made.others t new same got
      exact ⟨old, wasTask, keeps.1, keeps.2.1⟩
  · intro t new got
    by_cases same : t = tid
    · subst same
      exact (made.self new got).2.2.2 (fields.rseq t task found)
    · obtain ⟨old, wasTask, keeps⟩ := made.others t new same got
      exact keeps.2.2.2.2 (fields.rseq t old wasTask)

/-! ## The resume step -/

/-- The kernel in which the resumed call's step runs: `tid` is selected with its saved entry. -/
def started (k : KernelData) (tid : Tid) (task : Task) (entry : SyscallEntry) : KernelData :=
  ({ k with current := some tid } : KernelData).setTask tid { task with phase := .syscall entry }

/-- The operation chosen for a reached wait, before recording its outcome. -/
inductive ChosenBody (tid : Tid) (task : Task) (entry : SyscallEntry) (wait : Wait) (body : SysM Outcome) : Prop
  | interrupt : (waitOperations tid task entry wait).interrupt = some body → ChosenBody tid task entry wait body
  | retry : (waitOperations tid task entry wait).resume = .asCurrent body → ChosenBody tid task entry wait body
  | signal : (waitOperations tid task entry wait).resume = .signalOnly body → ChosenBody tid task entry wait body

theorem ChosenBody.chosen {tid : Tid} {task : Task} {entry : SyscallEntry} {wait : Wait}
    {body : SysM Outcome} : ChosenBody tid task entry wait body →
    (waitOperations tid task entry wait).interrupt = some body ∨
      (waitOperations tid task entry wait).resume = .asCurrent body ∨
      (waitOperations tid task entry wait).resume = .signalOnly body
  | .interrupt h => .inl h
  | .retry h => .inr (.inl h)
  | .signal h => .inr (.inr h)

/-- The return value decides whether the resumed call parks or saves a restart code. -/
def returnedTask (task : Task) (entry : SyscallEntry) (wait : Wait) (value : BitVec 64) : Task :=
  {task with
    phase := match Errno.restartCode? value with
      | some code => .interrupted entry code
      | none => .parked (entry.complete value)
    restartBlock := if value == Errno.ERESTART_RESTARTBLOCK.result then some wait.restartBlock else task.restartBlock}

/-- The exact task update between the wait body and the restoration of the selection. The
returned value is recorded with the resumed call's `entry` on the selected task, which is the
resumed one (`LinuxLemmas.ResumeCurrent.returns_current`). -/
inductive Recorded (wait : Wait) (entry : SyscallEntry) (k : KernelData) : Outcome → KernelData → Prop
  | returns (tid task value) : k.current = some tid → k.task? tid = some task →
    Recorded wait entry k (.returns value) (k.setTask tid (returnedTask task entry wait value))
  | blocked (task saved reason) : k.currentTask? = some task → task.phase = .blocked saved reason →
    Recorded wait entry k .blocked k
  | exits : Recorded wait entry k .exits k

def restoredSelection (old committed : KernelData) (out : Outcome) : Option Tid :=
  if out matches .exits then old.current.filter (fun t => (committed.task? t).any (·.exitWork.isNone))
  else old.current

/-- A successful retry at the raw syscall boundary. Its kernel is the result of the
actual wait body, its recorded outcome, restoration of the selection and release of the wait. -/
inductive RetryTrace (k u : KernelData) (tid : Tid) (task : Task) (entry : SyscallEntry) (wait : Wait) : Prop
  | intro {body : SysM Outcome} {c mid : Context} {out : Outcome} {committed : KernelData} {es} :
    ChosenBody tid task entry wait body → c.kernel = started k tid task entry →
    body.run c = .ok (out, mid) → Recorded wait entry mid.kernel out committed →
    (let final := {committed with current := restoredSelection k committed out}
     final.releaseOpenFilesChecked (wait.releaseOrder final.openFileHeld)) = .ok (u, es) →
    RetryTrace k u tid task entry wait

private theorem started_ready {k : KernelData} {tid : Tid} {task : Task} {entry : SyscallEntry}
    (found : k.task? tid = some task) : ReadyKept k (started k tid task entry) := by
  intro ready
  refine ⟨ready.root, ?_, ready.actions⟩
  unfold started
  rw [task?_setTask]
  split
  · rename_i same
    have old := ready.init
    rw [← same, found] at old
    exact old
  · exact ready.init

/-- From the body's footprint to the relation of the whole step. `final` is the kernel after the
outcome is recorded: the body's, with `tid` possibly parked or left interrupted. -/
private theorem resumed_of_body {k k2 final : KernelData} {tid : Tid} {task : Task}
    {entry : SyscallEntry} {selected : Option Tid}
    (found : k.task? tid = some task)
    (handled : Handled (started k tid task entry) k2)
    (others : ∀ t, t ≠ tid → final.task? t = k2.task? t)
    (spaces : final.spaces = k2.spaces) (tables : final.fileTables = k2.fileTables)
    (files : final.openFiles = k2.openFiles) (processes : final.processes = k2.processes)
    (host : final.hostFacts = k2.hostFacts) (execs : final.pendingExecs = k2.pendingExecs)
    (self : ∀ new, final.task? tid = some new → ∃ mid, k2.task? tid = some mid ∧
      new.space = mid.space ∧ new.fileTable = mid.fileTable ∧ new.process = mid.process ∧
      (mid.rseq = none → new.rseq = none) ∧
      ∀ e, ChildWaiting new.phase e → ChildWaiting mid.phase e ∨ mid.phase = .syscall e ∨ e = entry)
    (finalRows : HandlerTasks k2 final)
    (recorded : (tid = pid1 → task.signalPending = false) →
      Coverage.Pid1Kept (started k tid task entry) k2 → Coverage.Pid1Kept (started k tid task entry) final)
    (gone : final.task? tid = none → k2.task? tid = none)
    (sel : ∀ t, selected = some t → k.current = some t) :
    Resumed k ({ final with current := selected } : KernelData) tid task entry := by
  have replied := handled.replied
  have atStart : (started k tid task entry).task? tid = some { task with phase := .syscall entry } := by
    unfold started
    rw [task?_setTask, if_pos rfl]
  have elsewhere (t : Tid) (ne : t ≠ tid) : (started k tid task entry).task? t = k.task? t := by
    unfold started
    rw [task?_setTask, if_neg (fun same => ne same.symm)]
    rfl
  refine ⟨?_, ?_, ?_, sel, ?_, ?_, ?_, ?_, ?_⟩
  · intro id
    have same : ({ final with current := selected } : KernelData).space? id = k2.space? id := by
      simp only [KernelData.space?, spaces]
    rw [same]
    exact replied.exe id
  · intro id after got
    exact replied.tables id after (by simpa only [KernelData.fileTable?, tables] using got)
  · refine ⟨fun id after got => ?_, fun none => ?_⟩
    · exact replied.files.opened id after (by
        have same : ({ final with current := selected } : KernelData).openFiles = k2.openFiles :=
          files
        rw [same] at got
        exact got)
    · have here : k2.pendingExecs.isEmpty = true := replied.files.execs none
      rw [show ({ final with current := selected } : KernelData).pendingExecs = k2.pendingExecs
        from execs]
      exact here
  · intro t new ne got
    have was : k2.task? t = some new := (others t ne) ▸ got
    obtain ⟨old, origin, space, table, calls, waits, unregistered⟩ := replied.tasks t new was
    rw [elsewhere t ne] at origin
    refine ⟨old, origin, space, table, fun e pending => (calls e pending).1, fun e waiting => ?_,
      unregistered⟩
    rcases waits e waiting with waited | ⟨_, current⟩
    · exact waited
    · exact (ne (Option.some.inj current).symm).elim
  · intro new got
    obtain ⟨mid, was, space, table, _, unregistered, waiting⟩ := self new got
    obtain ⟨old, origin, space', table', calls, waits, unregistered'⟩ := replied.tasks tid mid was
    obtain rfl := Option.some.inj (atStart.symm.trans origin)
    refine ⟨space.trans space', table.trans table', fun e held => ?_,
      fun none => unregistered (unregistered' none)⟩
    rcases waiting e held with waited | pending | same
    · rcases waits e waited with bad | ⟨pending, _⟩
      · rcases bad with ⟨_, bad⟩ | ⟨_, bad⟩ <;> cases bad
      · cases pending
        rfl
    · cases (calls e pending).1
      rfl
    · exact same
  · intro ready
    have mid := handled.ready (started_ready found ready)
    refine ⟨host ▸ mid.root, ?_, ?_⟩
    · have init := mid.init
      by_cases same : pid1 = tid
      · subst same
        cases final_task : final.task? pid1 with
        | none =>
          rw [gone final_task] at init
          cases init
        | some new =>
          obtain ⟨between, was, _, _, process, _, _⟩ := self new final_task
          rw [was] at init
          change (final.task? pid1).map Task.process = _
          rw [final_task]
          simpa only [Option.map_some, process] using init
      · change (final.task? pid1).map Task.process = _
        rw [others pid1 same]
        exact init
    · intro pid p got
      exact mid.actions pid p (by simpa only [KernelData.process?, processes] using got)

  · have initial : HandlerTasks k (started k tid task entry) :=
      (HandlerTasks.same (u := {k with current := some tid}) rfl).trans
        (HandlerTasks.setTask found rfl (fun h => by cases h))
    exact ((initial.trans handled.tasks).trans finalRows).trans (.same rfl)
  · intro wait blocked safe
    have initial : Coverage.Pid1Kept k (started k tid task entry) := by
      apply (Coverage.Pid1Kept.of_tasks (u := {k with current := some tid}) rfl).trans
      exact Coverage.Pid1Kept.setTask _ _ _ (fun same => ⟨task, same ▸ found, .inr ⟨wait, blocked⟩⟩)
    have plain : NotFork (started k tid task entry) := by
      intro other saved chosen was pending
      obtain rfl : tid = pid1 := Option.some.inj chosen
      cases Option.some.inj (atStart.symm.trans was)
      cases pending
      exact (safe rfl).2
    exact (initial.trans (recorded (fun same => (safe same).1) (handled.kept plain).saved)).trans
      (.of_tasks rfl)

/-- PID 1 kept from `a` to `k`, then a task row replaced with a phase kept from `a`'s. -/
private theorem pid1Kept_setTask {a k : KernelData} {tid : Tid} {new : Task}
    (mid : Coverage.Pid1Kept a k)
    (kept : tid = pid1 → ∃ old, a.task? pid1 = some old ∧ Coverage.PhaseKept old.phase new.phase) :
    Coverage.Pid1Kept a (k.setTask tid new) := by
  intro last found
  rw [task?_setTask] at found
  split at found
  · rename_i same
    cases Option.some.inj found
    exact kept same
  · exact mid last found

/-- A reached wait releases some of the descriptions it holds. -/
private theorem releaseOrder_sub {wait : Wait} (gate : GateWait wait) (held : OpenFileId → Bool)
    {file : OpenFileId} (member : file ∈ wait.releaseOrder held) : file ∈ wait.references := by
  cases wait <;> first
    | exact False.elim gate
    | exact (List.mem_filter.mp member).1

/-- The end of a resume step: the selection is restored and the wait's descriptions released. -/
private theorem finish {k : KernelData} {tid : Tid} {task : Task} {entry : SyscallEntry}
    {wait : Wait} {selected : Option Tid} {last : KernelData} {es} {ctx : Context}
    (gate : GateWait wait)
    (made : Resumed k ({ ctx.kernel with current := selected } : KernelData) tid task entry)
    (ok : ReleaseOk wait.references ctx.kernel)
    (released : (let final := {ctx.kernel with current := selected}
      final.releaseOpenFilesChecked (wait.releaseOrder final.openFileHeld)) = .ok (last, es)) :
    Resumed k last tid task entry := by
  refine made.quiet (releaseMany ?_ released)
  rcases ok with old | plain
  · exact .inl (fun id sock got => old id sock got)
  · exact .inr (fun file member => plain file (releaseOrder_sub gate _ member))

private theorem finish_released {ctx last : Context} {selected : Option Tid} {wait : Wait} {v : BitVec 64}
    (ran : (do
      match (wait.releaseOrder ({ctx.kernel with current := selected} : KernelData).openFileHeld).foldlM
          (fun (current : KernelData) file => current.releaseOpenFileChecked file)
          ({ctx.kernel with current := selected} : KernelData) with
      | .ok released => setReleased released
      | .error reason => throw (Stop.gap reason)
      pure (0 : BitVec 64)).run ctx = .ok (v, last)) :
    ∃ es, (let final := {ctx.kernel with current := selected}
      final.releaseOpenFilesChecked (wait.releaseOrder final.openFileHeld)) = .ok (last.kernel, es) := by
  cases fold : (wait.releaseOrder ({ctx.kernel with current := selected} : KernelData).openFileHeld).foldlM
      (fun (current : KernelData) file => current.releaseOpenFileChecked file)
      ({ctx.kernel with current := selected} : KernelData) with
  | error reason =>
    rw [fold] at ran
    dsimp only at ran
    first
      | (obtain ⟨_, _, bad, _⟩ := run_bind_ok ran; cases bad)
      | cases ran
  | ok u =>
    rw [fold] at ran
    dsimp only at ran
    obtain ⟨_, _, emit, done_⟩ := run_bind_ok ran
    cases done_
    rw [setReleased_run] at emit
    cases emit
    refine ⟨KernelData.releaseOutputs ctx.kernel u, ?_⟩
    show KernelData.releaseOpenFilesChecked _ _ = _
    unfold KernelData.releaseOpenFilesChecked
    rw [fold]
    rfl

private theorem ReleaseOk.moved {files : List OpenFileId} {k u : KernelData}
    (ok : ReleaseOk files k) (sockets : u.sockets = k.sockets) (opened : u.openFiles = k.openFiles) :
    ReleaseOk files u := by
  rcases ok with old | plain
  · exact .inl (fun id sock got => old id sock (by simpa only [KernelData.socket?, sockets] using got))
  · exact .inr (fun file member f got => plain file member f (by rw [opened] at got; exact got))

private theorem run_else {α β : Type} {c : Prop} [Decidable c] {err : Stop} {f : α → SysM β}
    {y : SysM β} {ctx last : Context} {v : β}
    (ran : (if c then (throw err : SysM α) >>= f else y).run ctx = .ok (v, last)) :
    y.run ctx = .ok (v, last) := by
  split at ran
  · obtain ⟨_, _, bad, _⟩ := run_bind_ok ran
    cases bad
  · exact ran

private theorem run_else_guard {α β : Type} {c : Prop} [Decidable c] {err : Stop} {f : α → SysM β}
    {y : SysM β} {ctx last : Context} {v : β}
    (ran : (if c then (throw err : SysM α) >>= f else y).run ctx = .ok (v, last)) : ¬c := by
  intro yes
  rw [if_pos yes] at ran
  obtain ⟨_, _, impossible, _⟩ := run_bind_ok ran
  cases impossible

private theorem run_then {α β : Type} {c : Prop} [Decidable c] {err : Stop} {f : α → SysM β}
    {y : SysM β} {ctx last : Context} {v : β}
    (ran : (if c then y else (throw err : SysM α) >>= f).run ctx = .ok (v, last)) :
    y.run ctx = .ok (v, last) := by
  split at ran
  · exact ran
  · obtain ⟨_, _, bad, _⟩ := run_bind_ok ran
    cases bad

private theorem releaseAfter {c l : Context} {wait : Wait} {body : SysM Outcome} {out : Outcome}
    (ran : body.run c = .ok (out, l))
    (license : LicensedFrom (fun k => Files.DeliveryReady k ∧ OnlyVsockSockets k) wait body)
    (rows : Handled c.kernel l.kernel) (ready : Files.DeliveryReady c.kernel)
    (sockets : OnlyVsockSockets c.kernel) : ReleaseOk wait.references l.kernel :=
  license (c := c) (l := l) ⟨ready, sockets⟩ rows ran

set_option hygiene false in
/-- A branch of `resumeStep` that throws. -/
local macro "dead" : tactic => `(tactic|
  first | (cases tail; done) | (obtain ⟨_, _, bad, _⟩ := run_bind_ok tail; cases bad; done))

set_option hygiene false in
/-- `resumeStep` from the chosen body on: the step, the recorded outcome, the release. -/
local macro "resume_rest" : tactic => `(tactic|
  (obtain ⟨⟨body, interrupts⟩, c1, pureRan, tail⟩ := run_bind_ok tail
   cases pureRan
   dsimp only at tail
   have tail := run_else tail
   obtain ⟨_, c2, setRan, tail⟩ := run_bind_ok tail
   cases setRan
   obtain ⟨outcome, c3, bodyRan, tail⟩ := run_bind_ok tail
   obtain ⟨handled, noRestore⟩ := «ends» (.refl _) bodyRan
   have startedSockets : OnlyVsockSockets (started ctx.kernel tid task entry) := fun id sock got => sockets id sock got
   have releaseOk := releaseAfter bodyRan license handled ready1 startedSockets
   cases outcome with
   | returns value =>
     dsimp only at tail
     have permitsRestart := run_else_guard tail
     have tail := run_else tail
     obtain ⟨_, c6, modRan, tail⟩ := run_bind_ok tail
     obtain ⟨tid', cur, current', found', kernel'⟩ := run_modifyCurrentTask modRan
     have selectedNow : c3.kernel.current = some tid :=
       LinuxLemmas.ResumeCurrent.returns_current gate chosenBody.chosen bodyRan
     obtain rfl : tid = tid' := Option.some.inj (selectedNow.symm.trans current')
     have tail := run_get_bind tail
     obtain ⟨emitted, released⟩ := finish_released tail
     constructor
     · refine finish gate ?_ (releaseOk.moved (by rw [kernel']; rfl) (by rw [kernel']; rfl)) released
       rw [kernel']
       refine resumed_of_body found handled (fun t ne => ?_) rfl rfl rfl rfl rfl rfl (fun new got => ?_)
         ?_ ?_ (fun missing => ?_) (fun t chosen => by simpa using chosen)
       · rw [task?_setTask, if_neg (fun same => ne same.symm)]
       · rw [task?_setTask, if_pos rfl] at got
         cases got
         refine ⟨cur, found', rfl, rfl, rfl, fun none => none, fun e waiting => .inr (.inr ?_)⟩
         rcases waiting with ⟨w, held⟩ | ⟨code, held⟩
         · dsimp only at held
           split at held <;> cases held
         · dsimp only at held
           split at held <;> cases held
           rfl
       · apply HandlerTasks.setTask
         · exact found'
         · rfl
         · intro user
           dsimp only at user
           split at user <;> cases user
       · intro quiet mid
         refine pid1Kept_setTask mid fun same => ⟨{ task with phase := .syscall entry }, ?_, ?_⟩
         · rw [← same]
           unfold started
           rw [task?_setTask, if_pos rfl]
         · cases code : Errno.restartCode? value with
           | none =>
             try simp only [code]
             exact Or.inr ⟨entry, value, Or.inl rfl, rfl⟩
           | some n =>
             exact False.elim (permitsRestart (by simp [code, quiet same]))
       · rw [task?_setTask, if_pos rfl] at missing
         cases missing
     · refine RetryTrace.intro (es := emitted) chosenBody rfl bodyRan (.returns _ _ _ current' found') ?_
       rw [kernel'] at released
       exact released
   | blocked =>
     dsimp only at tail
     obtain ⟨cur, c5, curRan, tail⟩ := run_bind_ok tail
     rw [(run_getCurrentTask curRan).1] at tail
     cases curPhase : cur.phase with
     | blocked again held =>
     rw [curPhase] at tail
     dsimp only at tail
     have tail := run_else tail
     have tail := run_get_bind tail
     obtain ⟨emitted, released⟩ := finish_released tail
     constructor
     · refine finish gate ?_ releaseOk released
       exact resumed_of_body found handled (fun _ _ => rfl) rfl rfl rfl rfl rfl rfl
         (fun new got => ⟨new, got, rfl, rfl, rfl, fun none => none, fun e waiting => .inl waiting⟩)
         (.same rfl) (fun _ mid => mid) (fun missing => missing) (fun t chosen => by simpa using chosen)
     · exact RetryTrace.intro (es := emitted) chosenBody rfl bodyRan
         (.blocked _ _ _ (run_getCurrentTask curRan).2 curPhase) released
     | user | parked _ | syscall _ | interrupted _ _ | trapped _ | starting _ _ | exiting _
     | exec =>
       rw [curPhase] at tail
       dead
   | exits =>
     dsimp only at tail
     have tail := run_then tail
     have tail := run_get_bind tail
     have tail := run_else tail
     have tail := run_get_bind tail
     obtain ⟨emitted, released⟩ := finish_released tail
     constructor
     · refine finish gate ?_ releaseOk released
       exact resumed_of_body found handled (fun _ _ => rfl) rfl rfl rfl rfl rfl rfl
         (fun new got => ⟨new, got, rfl, rfl, rfl, fun none => none, fun e waiting => .inl waiting⟩)
         (.same rfl) (fun _ mid => mid) (fun missing => missing)
         (fun t chosen => by
           first
             | (simp only [ite_true] at chosen; exact (Option.filter_eq_some_iff.mp chosen).1)
             | exact (Option.filter_eq_some_iff.mp chosen).1
             | (simp only [Option.filter_eq_some_iff] at chosen; exact chosen.1))
     · exact RetryTrace.intro (es := emitted) chosenBody rfl bodyRan .exits released
   | restores context fp => exact (noRestore.1 context fp rfl).elim
   | executes work =>
     dsimp only at tail
     dead))

set_option maxHeartbeats 1600000 in
/-- One resume step of a task blocked on a reached wait. -/
theorem resumeStep_trace {tid : Tid} {ctx last : Context} {v : BitVec 64}
    (ready : Files.DeliveryReady ctx.kernel) (sockets : OnlyVsockSockets ctx.kernel)
    (waits : ∀ task entry wait, ctx.kernel.task? tid = some task →
      task.phase = .blocked entry wait → GateWait wait)
    (ran : (resumeStep tid).run ctx = .ok (v, last)) :
    ∃ task entry wait, ctx.kernel.task? tid = some task ∧ task.phase = .blocked entry wait ∧
      ctx.kernel.current ≠ some tid ∧ Resumed ctx.kernel last.kernel tid task entry ∧
      RetryTrace ctx.kernel last.kernel tid task entry wait := by
  unfold resumeStep at ran
  have tail := run_get_bind ran
  clear ran
  dsimp only at tail
  cases found : ctx.kernel.task? tid with
  | none => rw [found] at tail; cases tail
  | some task =>
  rw [found] at tail
  dsimp only at tail
  cases phase : task.phase with
  | blocked entry wait =>
    rw [phase] at tail
    dsimp only at tail
    by_cases selected : (ctx.kernel.current == some tid) = true
    · rw [if_pos selected] at tail
      cases tail
    rw [if_neg selected] at tail
    have idle : ctx.kernel.current ≠ some tid := fun same => selected (by simp [same])
    have gate := waits task entry wait found phase
    refine ⟨task, entry, wait, rfl, phase, idle, ?_⟩
    have ready1 : Files.DeliveryReady (started ctx.kernel tid task entry) :=
      started_ready found ready
    obtain ⟨interruptOk, resumeKind⟩ :=
      operationsReady (origin := started ctx.kernel tid task entry) ready1 tid task entry gate
    rcases resumeKind with ⟨b, eqR, «ends», license⟩ | ⟨st, eqR, «ends», license⟩
    · rw [eqR] at tail
      dsimp only at tail
      have chosenBody := ChosenBody.signal eqR
      resume_rest
    · rw [eqR] at tail
      dsimp only at tail
      obtain ⟨r, c0, ans, tail⟩ := run_bind_ok tail
      cases r with
      | none =>
        dsimp only at tail
        have chosenBody := ChosenBody.retry eqR
        resume_rest
      | some bodyI =>
        have prov : (waitOperations tid task entry wait).interrupt = some bodyI := by
          cases hI : (waitOperations tid task entry wait).interrupt with
          | none => rw [hI] at ans; cases ans
          | some b' =>
            rw [hI] at ans
            dsimp only at ans
            obtain ⟨_, _, _, fin⟩ := run_bind_ok ans
            split at fin
            · cases fin
            · cases fin
              rfl
        obtain ⟨«ends», license⟩ := interruptOk bodyI prov
        dsimp only at tail
        have chosenBody := ChosenBody.interrupt prov
        resume_rest
  | user => rw [phase] at tail; cases tail
  | parked context => rw [phase] at tail; cases tail
  | syscall saved => rw [phase] at tail; cases tail
  | interrupted saved code => rw [phase] at tail; cases tail
  | trapped trap => rw [phase] at tail; cases tail
  | starting context address => rw [phase] at tail; cases tail
  | exiting work => rw [phase] at tail; cases tail
  | exec => rw [phase] at tail; cases tail

theorem resumeStep_ready {tid : Tid} {ctx last : Context} {v : BitVec 64}
    (ready : Files.DeliveryReady ctx.kernel) (sockets : OnlyVsockSockets ctx.kernel)
    (waits : ∀ task entry wait, ctx.kernel.task? tid = some task →
      task.phase = .blocked entry wait → GateWait wait)
    (ran : (resumeStep tid).run ctx = .ok (v, last)) :
    ∃ task entry wait, ctx.kernel.task? tid = some task ∧ task.phase = .blocked entry wait ∧
      ctx.kernel.current ≠ some tid ∧ Resumed ctx.kernel last.kernel tid task entry := by
  obtain ⟨task, entry, wait, hit, phase, off, rows, _⟩ := resumeStep_trace ready sockets waits ran
  exact ⟨task, entry, wait, hit, phase, off, rows⟩

/-- A successful retry, including stack growth and driver release, resumes a task
that was blocked in the source kernel. Any task selected afterward was selected before. -/
theorem resume_rows {k : KernelData} {tid : Tid} {answers cpu result}
    (ready : Files.DeliveryReady k) (sockets : OnlyVsockSockets k)
    (waits : ∀ task entry wait, k.task? tid = some task →
      task.phase = .blocked entry wait → GateWait wait)
    (ran : Syscalls.run k answers (Syscalls.resume tid) cpu = .ok result) :
    ∃ task entry wait, k.task? tid = some task ∧ task.phase = .blocked entry wait ∧
      k.current ≠ some tid ∧ Resumed k result.kernel tid task entry := by
  obtain ⟨v, last, body, kernel⟩ := run_value ran
  rw [kernel]
  unfold Syscalls.resume at body
  refine Installs.retry_fields
    (P := fun g => Quiet k g ∧ OnlyVsockSockets g)
    (Q := fun u => ∃ task entry wait, k.task? tid = some task ∧ task.phase = .blocked entry wait ∧
      k.current ≠ some tid ∧ Resumed k u tid task entry)
    (fun g id start count permissions kind held => ?_) (fun held ran => ?_) ⟨.refl k, sockets⟩ body
  · refine ⟨held.1.trans (Quiet.grow g id start count permissions kind), ?_⟩
    unfold StackGrowth.grow
    split <;> exact held.2
  · unfold withDriverReleaseOnCompletion at ran
    have tail := run_get_bind ran
    split at tail
    rotate_left
    · cases tail
    obtain ⟨value, mid, stepRan, tail⟩ := run_bind_ok tail
    have lookup : ∀ t, _ = k.task? t := fun t => show _ from
      congrArg (fun tasks => tasks.get? t) held.1.tasks
    obtain ⟨task, entry, wait, found, phase, idle, stepRows⟩ :=
      resumeStep_ready ((Handled.of_quiet held.1).ready ready) held.2
        (fun t e w hit => waits t e w (lookup tid ▸ hit)) stepRan
    have made := stepRows.after_quiet held.1
    refine ⟨task, entry, wait, lookup tid ▸ found, phase, fun sel => idle (held.1.current.trans sel), ?_⟩
    have tail := run_get_bind tail
    split at tail
    · obtain ⟨_, c, sweep, fin⟩ := run_bind_ok tail
      cases fin
      exact made.quiet (Quiets.driver _ sweep)
    · cases tail
      exact made

/-- The fields across `Syscalls.resume`. -/
theorem Fields.resume_files_ready {s : KernelState} {tid : Tid} {answers cpu result}
    (fields : Fields s s.external) (sockets : OnlyVsockSockets s.external)
    (waits : ∀ task entry wait, s.external.task? tid = some task →
      task.phase = .blocked entry wait → GateWait wait)
    (ran : Syscalls.run s.external answers (Syscalls.resume tid) cpu = .ok result) :
    Fields s result.kernel ∧ FilesKept s.external result.kernel := by
  obtain ⟨_, _, _, found, phase, idle, made⟩ := resume_rows fields.ready sockets waits ran
  exact ⟨Fields.resumed fields found phase idle made, made.files⟩

end Resume

end ProvableZdr.Gate.Proof
