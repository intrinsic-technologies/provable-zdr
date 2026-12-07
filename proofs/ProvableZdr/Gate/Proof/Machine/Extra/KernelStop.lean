import ProvableZdr.Gate.Proof.Machine.Extra.WaitOperands
import ProvableZdr.Gate.LinuxLemmas.LoadInit

/-! Stop-safety facts carried from the issuing instruction to reply or retry. -/

namespace ProvableZdr.Gate.Proof.Extra
open Spec Spec.Gate LinuxUser LinuxUserPrelude

namespace KernelStop

def entryOf : Task.Phase → Option SyscallEntry
  | .syscall e | .blocked e _ | .interrupted e _ => some e
  | _ => none

def issued (h : List Edge) (tid : Tid) (entry : SyscallEntry) : Prop :=
  ∃ (pre : List Edge) (x : Edge) (tail : List Edge) (i : StepInputs)
    (owner : KernelData.UserExecution x.before.external tid) (mid : KernelState),
    h = pre ++ x :: tail ∧ x.decision = .run i ∧
    Attempt.run P x.before owner i = .syscall mid ∧
    entry.context = Machine.ThreadContext.capture mid ∧
    ∀ y ∈ tail, ∀ k ∈ [y.before.external, y.after.external],
      ∃ t, k.task? tid = some t ∧ entryOf t.phase = some entry

def usableFiles (k : KernelData) : Prop :=
  ∀ id f, k.openFiles.openFiles.get? id = some f →
    match f.target with
    | .pipe p => (k.pipe? p).isSome = true
    | .socket i => (k.socket? i).isSome = true
    | .epoll _ => False
    | _ => True

/-- Two descriptions of a live socket identify the same open file. Descriptors
in different tasks may refer to that file. -/
def SocketOwnership (k : KernelData) : Prop :=
  ∀ sid sock f g x y, k.socket? sid = some sock →
    k.openFiles.openFiles.get? f = some x → k.openFiles.openFiles.get? g = some y →
    x.target = .socket sid → y.target = .socket sid → f = g

def SocketIdsBelowNext (k : KernelData) : Prop :=
  ∀ sid sock, k.socket? sid = some sock → sid < k.sockets.nextSocket

theorem SocketOwnership.of_rows {k u : KernelData} (own : SocketOwnership k) (files : usableFiles k)
    (rows : ∀ id f, u.openFiles.openFiles.get? id = some f → k.openFiles.openFiles.get? id = some f) :
    SocketOwnership u := by
  intro sid _ f g x y _ fx gy xt yt
  have present := files f x (rows f x fx)
  rw [xt] at present
  obtain ⟨sock, prior⟩ := Option.isSome_iff_exists.mp present
  exact own sid sock f g x y prior (rows f x fx) (rows g y gy) xt yt

theorem held_by_wait {k : KernelData} {tid task wait file}
    (row : k.task? tid = some task) (held : task.heldWait = some wait) (ref : file ∈ wait.references) :
    k.openFileHeld file = true := by
  apply Bool.or_eq_true_iff.mpr
  left
  apply Bool.or_eq_true_iff.mpr
  right
  exact List.any_eq_true.mpr ⟨(tid,task),Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr row,
    by simpa only [held,Option.any_some,List.contains_iff_mem] using ref⟩

def retainedFile (k : KernelData) (w : Wait) : Prop :=
  ∀ id ∈ w.references, ∃ f, k.openFiles.openFiles.get? id = some f ∧
    (∀ p, f.target = .pipe p → f.hasFlag Syscalls.Files.OpenFlags.O_NONBLOCK = false)

/-- A failed VSOCK connection holds `ECONNRESET`, as lean-x86's `socketValid` requires. On
lean-x86 a socket has no separate pending error: a reset moves it to `.failed`. -/
def socketErrors (k : KernelData) : Prop :=
  ∀ id sock, k.socket? id = some sock →
    ∀ peer e, sock.vsockState? = some (.failed peer e) → e = .ECONNRESET

/-- Formerly: a connect wait on a connection whose transport was reset has `ECONNRESET` pending.
On lean-x86 a connection has no transport state and a socket no pending error (a reset moves the
socket to `.failed _ .ECONNRESET`, which `socketErrors` covers), so nothing is left to state. The
clause stays in `KernelStop.blocked` so its producers and consumers keep their shape. -/
def resetError (_k : KernelData) (_w : Wait) : Prop := True

def copyRanges (k : KernelData) (t : Task) (access : AddressSpace.Access)
    (bs : List UserBuffer) (done left : Nat) : Prop :=
  done + left ≤ Syscalls.Files.maxRwCount ∧
    ∀ b ∈ bs, ∀ offset length, offset + length ≤ b.length →
      k.pastEndStop? t.space access (b.address + offset) length = none

def waitArgs (s : KernelState) (tid : Tid) (t : Task) (e : SyscallEntry) (w : Wait) : Prop :=
  let a := Engine.syscallArguments e.context
  match w with
  | .child target status usage =>
    tid = pid1 ∧ Engine.syscallNumber e.context = 61 ∧ status = a.arg2 ∧ usage = a.arg4 ∧
    usage = 0 ∧ AddressSpace.isUserRange status.toNat 4 = true ∧
    ∃ child : Tid, 0 < child.val ∧ child.val < pidMaxLimit ∧
      (a.arg1.setWidth 32).toNat = child.val ∧ (target = .pid child ∨ target = .stalePid)
  | .pipeRead _ b n => copyRanges s.external t .write [⟨b.toNat, n⟩] 0 n
  | .pipeWrite _ b n done => copyRanges s.external t .read [⟨b.toNat, n⟩] done n
  | .pipeReadv _ bs n => copyRanges s.external t .write bs 0 n
  | .pipeWritev _ bs n done => copyRanges s.external t .read bs done n
  | .socket (.vsock (.send it)) => copyRanges s.external t .read it.buffers it.completed it.remaining
  | .socket (.vsock (.receive it)) => copyRanges s.external t .write it.buffers it.completed it.remaining ∧
    ∃ a, it.buffers = [⟨a, it.remaining⟩] ∧ ∀ i < it.remaining, Pid1BssAddress (a + i)
  | _ => True

def childWait (e : SyscallEntry) (w : Wait) : Prop :=
  (Engine.syscallNumber e.context = 34 ∧ w = .pause) ∨
  (Engine.syscallNumber e.context = 1 ∧ ∃ f b n done, w = .pipeWrite f b n done)

end KernelStop

open KernelStop in
structure KernelStop (h : List Edge) (s : KernelState) : Prop where
  debug : ∀ tid r, taskResume? s tid = some r → Machine.debugPending (r.ctx.installUser s) = false
  issue : ∀ tid t e, s.external.task? tid = some t → entryOf t.phase = some e → issued h tid e
  files : usableFiles s.external
  sockets : s.external.socketWaitsValid = true ∧ socketErrors s.external
  held : ∀ tid t w, s.external.task? tid = some t → t.heldWait = some w →
    retainedFile s.external w
  blocked : ∀ tid t e w, s.external.task? tid = some t → t.phase = .blocked e w →
    (tid = pid1 ∨ childExecutable s tid ≠ some 4) →
    waitArgs s tid t e w ∧ resetError s.external w ∧ (tid ≠ pid1 → childWait e w) ∧
      (tid = pid1 → ParentWaitArgs e w)
  signals : ∀ tid t p, s.external.task? tid = some t → s.external.process? t.process = some p →
    ∀ i : Signal.Info, i ∈ t.pendingSignals ∨ i ∈ p.sharedPending → Signal.defaultAction i.number ≠ .stop
  exitWork : ∀ tid t, s.external.task? tid = some t →
    t.robustHead = 0 ∧ ∀ w, t.exitWork = some w → w.childTidStore = none
  ownership : SocketOwnership s.external ∧ SocketIdsBelowNext s.external

namespace KernelStop

/-- A blocked PID-1 row retains the arguments of its issuing syscall. -/
theorem pid1WaitArgs {h s t entry wait} (stop : KernelStop h s)
    (found : s.external.task? pid1 = some t) (phase : t.phase = .blocked entry wait) :
    ParentWaitArgs entry wait :=
  (stop.blocked _ _ _ _ found phase (.inl rfl)).2.2.2 rfl

theorem child_of_blocked_wait4 {h s t entry wait} (stop : KernelStop h s)
    (found : s.external.task? pid1 = some t) (phase : t.phase = .blocked entry wait)
    (number : Engine.syscallNumber entry.context = 61) :
    ∃ target addr usage, wait = .child target addr usage :=
  (stop.pid1WaitArgs found phase).wait4 number

/-- A blocked PID-1 wait names one of PID 1's waiting calls: never `fork`, `kill` or `pipe2`. -/
theorem pid1_blocked_number {h s t entry wait} (stop : KernelStop h s)
    (found : s.external.task? pid1 = some t) (phase : t.phase = .blocked entry wait) :
    Engine.syscallNumber entry.context ∈ ([0, 1, 20, 34, 42, 61, 230] : List (BitVec 64)) :=
  (stop.pid1WaitArgs found phase).number

theorem pid1_open_not_blocked {h s t entry wait} (stop : KernelStop h s)
    (found : s.external.task? pid1 = some t) (phase : t.phase = .blocked entry wait) :
    (Engine.syscallNumber entry.context).toNat ≠ 2 :=
  (stop.pid1WaitArgs found phase).not_open

theorem pid1_blocked_write_disjoint {h s t entry wait} (stop : KernelStop h s)
    (found : s.external.task? pid1 = some t) (phase : t.phase = .blocked entry wait)
    {Q : Nat → Prop} (bounds : AvoidRel.SyscallWriteDisjoint Q s.external
      (Engine.syscallNumber entry.context) (Engine.syscallArguments entry.context)) :
    PrefixResume.WaitWriteDisjoint Q pid1 wait :=
  (stop.pid1WaitArgs found phase).writeDisjoint bounds

/-- The saved context of the selected user is the actual processor at the switch. -/
theorem liveDebug {h s tid t} (stop : KernelStop h s) (cur : s.external.current = some tid)
    (row : s.external.task? tid = some t) (user : t.phase = .user) : Machine.debugPending s = false :=
  stop.debug tid ⟨false, (Machine.ThreadContext.capture s).RIP.toNat, Machine.ThreadContext.capture s⟩
    (by simp [taskResume?, row, user, cur])

private theorem loaderFacts {p exe argv envp cfg boot choice s}
    (loaded : (Loader.loadInit p exe argv envp cfg boot choice).toOption = some s) :
    Machine.debugPending s = false ∧ s.external.socketWaitsValid = true ∧
      ∃ t, s.external.task? pid1 = some t ∧ t.robustHead = 0 := by
  obtain ⟨_, rfl⟩ := LinuxLemmas.loadInit_build loaded
  exact ⟨rfl, rfl, _, rfl, rfl⟩

/-- Boot has one live user context, empty queues and no pending syscall or wait. -/
theorem boot {b s} (loaded : sBoot installed gateElf b = some s) : KernelStop [] s := by
  have initial : Machine.debugPending s = false ∧ s.external.socketWaitsValid = true ∧
      ∃ t, s.external.task? pid1 = some t ∧ t.robustHead = 0 := by
    unfold sBoot at loaded
    cases exe : readExecutable gateElf with
    | error err => simp [exe, Except.toOption] at loaded
    | ok image =>
      simp only [exe, Except.toOption] at loaded
      exact loaderFacts (p := P) (exe := image) (argv := b.arguments) (envp := b.environmentOptions)
        (cfg := _) (boot := _) (choice := b.choice) loaded
  obtain ⟨clear, valid, init, atInit, robust⟩ := initial
  have one {tid t} (hit : s.external.task? tid = some t) : tid = pid1 :=
    (ProcessDomain.boot loaded).onlyTask tid t hit
  obtain ⟨procFacts, task, atTask, user⟩ := boot_pid1_process loaded
  obtain rfl := Option.some.inj (atInit.symm.trans atTask)
  obtain ⟨_, procRow, procId, _⟩ := procFacts.task
  cases Option.some.inj (atInit.symm.trans procRow)
  have queues := Cleanup.boot_pid1_signals_quiet loaded
  constructor
  · intro tid r resume
    cases row : s.external.task? tid with
    | none => simp [taskResume?, row] at resume
    | some t =>
      obtain rfl := one row
      cases Option.some.inj (atInit.symm.trans row)
      simp only [taskResume?, atInit, Option.bind_eq_bind, Option.bind_some, user] at resume
      split at resume <;> cases resume
      exact clear
  · intro tid t e row saved
    obtain rfl := one row
    cases Option.some.inj (atInit.symm.trans row)
    simp [user, entryOf] at saved
  · intro id f hit
    rw [boot_no_files loaded id] at hit
    contradiction
  · refine ⟨valid, ?_⟩
    intro id sock hit
    rw [boot_socket_none loaded id] at hit
    contradiction
  · intro tid t w row held
    obtain rfl := one row
    cases Option.some.inj (atInit.symm.trans row)
    simp [Task.heldWait, user] at held
  · intro tid t e w row blocked
    obtain rfl := one row
    cases Option.some.inj (atInit.symm.trans row)
    rw [user] at blocked
    contradiction
  · intro tid t p row group i queued
    obtain rfl := one row
    cases Option.some.inj (atInit.symm.trans row)
    rw [procId] at group
    simp [(queues.task _ atInit).1, queues.group _ group] at queued
  · intro tid t row
    obtain rfl := one row
    cases Option.some.inj (atInit.symm.trans row)
    exact ⟨robust, fun w => by simp [Task.exitWork, user]⟩
  · constructor
    · intro sid _ _ _ _ _ hit
      rw [boot_socket_none loaded sid] at hit
      contradiction
    · intro sid _ hit
      rw [boot_socket_none loaded sid] at hit
      contradiction

end KernelStop
end ProvableZdr.Gate.Proof.Extra
