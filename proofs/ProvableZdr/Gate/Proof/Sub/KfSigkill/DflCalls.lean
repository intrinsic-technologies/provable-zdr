import ProvableZdr.Gate.Proof.Sub.KfSigkill.DflFrame
import ProvableZdr.Gate.Proof.Sub.KfFields.LimitParentCalls
import ProvableZdr.Gate.Proof.Machine.KernelFrame.LimitChange
import ProvableZdr.Gate.Proof.Machine.KernelFrame.ForkImage
import ProvableZdr.Gate.Proof.Machine.ChildHandlers

/-! # `SigkillDfl` through the handlers of a pending call

The walk is the one of `Sub/MTruncate/InitSigCalls.lean` for this property: the handlers
that keep the whole process table (`ExecLimits.ordinary_groups`), the transfers
(`TaskIO.dispatch`), the gate waits (`RetryWalk`, `TaskRetry.doWait`), the clock, `nanosleep` and
`prlimit`. Two leaves differ:

* PID 1's `kill` (62) is walked here from a kernel ready for default delivery (the frame of
  `Handlers.kill`), with no target facts: every row update keeps the signal table, and the fatal
  tail (`SendSignal.killCaller`) is `Exit.fatal` with a peer (`fatal`).
* `fork` (57) adds the child's group with the parent's signal table (`Forks.Made.actions`).

A child's `execve` and `exit_group` come in as hypotheses here (`DflExec.lean`). -/

namespace ProvableZdr.Gate.Proof.KfSigkill
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls Walk Execs
open Files.WriteActions (KernelKeeps)

namespace Dfl

/-! ## The generic walks' rules -/

instance : Sub.KfFields.RetryWalk.Property SigkillDfl where
  tables h _ _ _ _ _ groups := Keeps.of_processes groups h
  task h _ _ _ _ := Keeps.setTask _ _ _ h
  stores h edits := Keeps.memory (Procs.MemoryFrame.of_stores edits) h
  queue id _ h := Keeps.modifyTask _ id _ h
  fatal pid proc status members h := Keeps.groupExit _ pid proc status members h
  reap gone parent _ h := Keeps.modifyProcess _ parent _ (fun _ => rfl) (Keeps.reap _ gone h)
  grow _ h := Keeps.stackGrow _ _ _ _ _ _ h

instance : Sub.KfFields.TaskIO.Edits SigkillDfl where
  tables h _ _ _ _ groups := Keeps.of_processes groups h
  sync {k} id h := Keeps.of_processes (Handlers.syncFile k id).processes h

/-! ## A fatal signal with a peer -/

/-- Copy of the proof of G5's `fatal` (`InitSigExec.lean`) for `SigkillDfl`: a fatal signal from a
kernel ready for default delivery ends a group that is not init's, which has PID 1 as a peer, so
it only stages the group exit. -/
theorem fatal {c last : Context} {pid status value} (ready : Files.DeliveryReady c.kernel)
    (m : SigkillDfl c.kernel) (ran : (Exit.fatal pid status).run c = .ok (value,last)) :
    SigkillDfl last.kernel := by
  by_cases init : pid = .namespaceInit
  · subst pid
    unfold Exit.fatal at ran
    simp only [StateT.run_bind, StateT.run_get, pure_bind, Files.check_init_exit_eq, ready.root] at ran
    contradiction
  have ok : pid.requireNotGlobalInit c.kernel.hostFacts.nestedPidNamespace = .ok () := by
    simp [ProcessId.requireNotGlobalInit,init]
  cases group : c.kernel.process? pid with
  | none =>
    unfold Exit.fatal at ran
    simp only [StateT.run_bind, StateT.run_get, pure_bind, Files.check_init_exit_eq, ok, liftRequire,
      StateT.run_pure, Files.commit_group_eq, group] at ran
    contradiction
  | some proc =>
    obtain ⟨t, hit, identity⟩ := Option.map_eq_some_iff.mp ready.init
    have peer := ChildKept.fewer_threads hit (fun eq => init (eq.symm.trans identity))
    rw [fatal_run_with_peer status group (Nat.ne_of_lt peer) ok] at ran
    cases ran
    exact Keeps.of_rows (ScheduleRows.group_exit ..) m

/-! ## Handlers -/

/-- The handlers that keep the whole Walk.process table. -/
theorem ordinary {s : KernelState} {tid answers r} (mi : MachineInv s) (old : SigkillDfl s.external)
    (call : KernelData.PendingSyscall s.external tid)
    (member : (Engine.syscallNumber call.entry.context).toNat ∈ [2,3,8,9,10,11,12,16,33,34,41,117,119,158,218,293,318])
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) :
    SigkillDfl r.kernel :=
  Keeps.of_processes (Sub.KfFields.ExecLimits.ordinary_groups mi call member ran) old

/-- `read`, `write`, `readv`, `writev`. -/
theorem transfer {s : KernelState} {tid answers r} (mi : MachineInv s) (old : SigkillDfl s.external)
    (call : KernelData.PendingSyscall s.external tid)
    (member : (Engine.syscallNumber call.entry.context).toNat ∈ [0,1,19,20])
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) :
    SigkillDfl r.kernel :=
  Sub.KfFields.TaskIO.dispatch mi old call member ran

private theorem retrying {k : KernelData} {α} {op : SysM α} (old : SigkillDfl k) (sockets : OnlyVsockSockets k)
    (ready : Files.DeliveryReady k) (free : VM.NoKvm k) (keeps : Sub.KfFields.RetryWalk.Keeps SigkillDfl op)
    {ctx last out} (init : ctx.kernel = k) (ran : (growingStacks op).run ctx = .ok (out,last)) :
    SigkillDfl last.kernel := by
  apply KernelFrame.stack_retries (Q := fun _ u => SigkillDfl u) _ ran
  intro c next out g body
  have start : Sub.KfFields.RetryWalk.State SigkillDfl ctx.kernel := by
    rw [init]; exact ⟨old,ready,free,sockets⟩
  have raised : Sub.KfFields.RetryWalk.State SigkillDfl c.kernel := g.induct_state start fun _ id a n m hit prev => by
    have later := Sub.KfFields.RetryWalk.BodyEdits.grow (F := SigkillDfl) hit prev.1
    unfold StackGrowth.grow at later ⊢
    split at later <;> rename_i eq <;> simp only [eq,ite_true] <;>
      exact ⟨later,⟨prev.2.1.root,prev.2.1.init,prev.2.1.actions⟩,⟨prev.2.2.1.files,prev.2.2.1.vms⟩,prev.2.2.2⟩
  exact (keeps raised body).1

private theorem wait (raw : RawArguments) : Sub.KfFields.RetryWalk.Keeps SigkillDfl (Wait4.execute raw) := by
  unfold Wait4.execute
  repeat' (try dsimp only) <;> (try simp only [pure_bind]) <;> first
    | with_reducible exact Sub.KfFields.TaskRetry.doWait _ _ _ _
    | with_reducible apply KernelKeeps.ret (base := Sub.KfFields.RetryWalk.State SigkillDfl)
    | with_reducible apply KernelKeeps.stop (base := Sub.KfFields.RetryWalk.State SigkillDfl)
    | with_reducible refine KernelKeeps.seq (KernelKeeps.stop _) (fun _ => ?_)
    | split

private theorem connect (args : Socket.Connect.Arguments) :
    Sub.KfFields.RetryWalk.Keeps SigkillDfl (Socket.Connect.execute args) := by
  intro c last out held ran
  apply Procs.ConnectCall.body_preserves (S := Sub.KfFields.RetryWalk.State SigkillDfl)
    (Q := fun _ u => Sub.KfFields.RetryWalk.State SigkillDfl u)
    (fun _ {_} h => h) _ (fun _ => Sub.KfFields.TaskRetry.block _) args ⟨held,held.2.2.2⟩ ran
  intro id st ctx last v h op
  have sock := Files.PreservesProtocols.setState id st h.2.2.2 op
  cases op; exact Sub.KfFields.TaskRetry.bodyTables h (sock := sock)

theorem Keeps.wake (k : KernelData) (pid : ProcessId) (tid : Tid) (sig : Nat) :
    Keeps k (k.wakeForSignal pid tid sig).1 := by
  intro h
  unfold KernelData.wakeForSignal
  dsimp only [Id.run, pure, bind]
  repeat' split
  all_goals first
    | exact h
    | exact Keeps.modifyTask _ _ _ h
    | exact Keeps.modifyTask _ _ _ (Keeps.modifyProcess _ _ _ (fun _ => rfl) h)

/-! ## `kill` (62), from a kernel ready for default delivery -/

/-- SIGKILL's default disposition, on a kernel ready for default delivery. -/
def Both (k : KernelData) : Prop := SigkillDfl k ∧ Files.DeliveryReady k

/-- Every successful run of the action keeps `Both`. -/
abbrev BAct {α : Type} (op : SysM α) := KernelKeeps Both op

namespace BAct

theorem of {α : Type} {op : SysM α} (handled : Walk.Action op) (act : Act op) : BAct op :=
  fun h ran => ⟨act h.1 ran, (handled ran).ready h.2⟩

theorem read {α : Type} {op : SysM α} (reads : Walk.Reads op) : BAct op :=
  fun h ran => reads ran ▸ h

theorem inspect {α : Type} (f : Context → SysM α) (next : ∀ ctx, Both ctx.kernel → BAct (f ctx)) :
    BAct (get >>= f) := by
  intro c last out h ran
  simp only [StateT.run_bind, StateT.run_get, pure_bind] at ran
  exact next c h h ran

theorem process (pid : ProcessId) (f : Process → Process) (keep : ∀ p, (f p).signalActions = p.signalActions) :
    BAct (modifyKernel fun k => k.modifyProcess pid f) := by
  rintro c _ _ h ⟨⟩
  exact ⟨Keeps.modifyProcess _ _ _ keep h.1, (Handled.modifyProcess _ _ _ keep).ready h.2⟩

theorem set_wake {k woken : KernelData} {pid : ProcessId} {t : Tid} {sig : Nat} {recipient : Option Tid}
    {target : ProcessId} {f : Process → Process}
    (eq : k.wakeForSignal pid t sig = (woken, recipient)) (h : Both k)
    (keep : ∀ p, (f p).signalActions = p.signalActions) :
    BAct (setKernel (woken.modifyProcess target f)) := by
  rintro _ _ _ _ ⟨⟩
  have w := Keeps.wake k pid t sig h.1
  rw [eq] at w
  exact ⟨Keeps.modifyProcess _ _ _ keep w,
    (Handled.modifyProcess _ _ _ keep).ready ((Handled.wake_eq eq).ready h.2)⟩

theorem set_wake' {k : KernelData} {pid : ProcessId} {t : Tid} {sig : Nat}
    {target : ProcessId} {f : Process → Process} (h : Both k)
    (keep : ∀ p, (f p).signalActions = p.signalActions) :
    BAct (setKernel ((k.wakeForSignal pid t sig).1.modifyProcess target f)) := by
  rintro _ _ _ _ ⟨⟩
  exact ⟨Keeps.modifyProcess _ _ _ keep (Keeps.wake k pid t sig h.1),
    (Handled.modifyProcess _ _ _ keep).ready ((Handled.wake k pid t sig).ready h.2)⟩

theorem killCaller (pid : ProcessId) (sig : Nat) : BAct (SendSignal.killCaller pid sig) := by
  intro c last v h ran
  unfold SendSignal.killCaller at ran
  exact ⟨fatal h.2 h.1 ran, (Handled.fatal h.2 ran).1.ready h.2⟩

end BAct

theorem discardStop (pid : ProcessId) (signal : Nat) : Act (SendSignal.discardInitStop pid signal) := by
  unfold SendSignal.discardInitStop
  repeat' first
    | with_reducible refine Act.inspect _ (fun _ saved => ?_)
    | (rintro _ _ _ _ ⟨⟩
       exact Keeps.of_processes rfl (Keeps.modifyProcess _ _ _ (fun _ => rfl) saved))
    | dfl_walk

theorem sendAction (group : Process) (signal : Nat) : Act (SendSignal.action group signal) := by
  unfold SendSignal.action
  repeat' dfl_walk

theorem required {α : Type} (r : Recorded α) (fact : MissingFact) : Act (r.require fact) := by
  unfold Recorded.require liftRequire
  repeat' dfl_walk

theorem succeeds (err : Errno) : Act (readSucceedsOr err) := by
  unfold readSucceedsOr
  repeat' dfl_walk

theorem sendIgnored (k pid blocked action signal) :
    Act (SendSignal.ignored k pid blocked action signal) := by
  unfold SendSignal.ignored
  repeat' first | with_reducible apply required | dfl_walk

/-- lean-x86: a queued signal's allocation is the reply's `readSucceedsOr EAGAIN`. -/
theorem queueAllocation : Act SendSignal.QueueAllocation.read := by
  unfold SendSignal.QueueAllocation.read
  repeat' first | with_reducible apply succeeds | dfl_walk

theorem queueEntry (sender senderTgid target receiver signal code) :
    Act (SendSignal.queueEntry sender senderTgid target receiver signal code) := by
  unfold SendSignal.queueEntry
  repeat' first | with_reducible exact queueAllocation | with_reducible apply succeeds | dfl_walk

macro "both_walk" : tactic => `(tactic| (try dsimp only) <;> first
  | with_reducible exact ProvableZdr.Gate.Proof.KfSigkill.Dfl.BAct.read Walk.Reads.getState
  | with_reducible exact ProvableZdr.Gate.Proof.KfSigkill.Dfl.BAct.read Walk.Reads.task
  | with_reducible exact ProvableZdr.Gate.Proof.KfSigkill.Dfl.BAct.read Walk.Reads.answer
  | with_reducible apply Files.WriteActions.KernelKeeps.ret
  | with_reducible apply Files.WriteActions.KernelKeeps.stop
  | with_reducible apply Files.WriteActions.KernelKeeps.branch
  | with_reducible refine ProvableZdr.Gate.Proof.KfSigkill.Dfl.BAct.inspect _ (fun _ _ => ?_)
  | with_reducible refine Files.WriteActions.KernelKeeps.seq ?_ (fun _ => ?_)
  | split)

/-- lean-x86: `kill` of a PID outside the model peeks the environment's choice and
consumes it only when admitted; it reads answers only. -/
private theorem externalChoice (signal : Nat) (known capableKill : Bool) :
    BAct (Kill.ExternalChoice.read? signal known capableKill) := by
  apply BAct.read
  have drop : Walk.Reads (discard readAnswer) := by
    rintro ⟨k, answers, events, failed, cpu⟩ _ _ run
    cases answers <;> cases run; rfl
  unfold Kill.ExternalChoice.read?
  repeat' first
    | with_reducible exact drop
    | with_reducible exact Walk.Reads.peekAnswer
    | reads_step

set_option maxHeartbeats 3000000 in
private theorem killBody (raw : RawArguments) : BAct (Kill.execute raw) := by
  unfold Kill.execute
  repeat' first
    | with_reducible exact externalChoice _ _ _
    | exact BAct.set_wake (by assumption) (by assumption) (by intro _; rfl)
    | exact BAct.set_wake' (by assumption) (by intro _; rfl)
    | exact BAct.process _ _ (by intro _; rfl)
    | with_reducible exact BAct.killCaller _ _
    | with_reducible exact BAct.of (Handlers.discardStop ..) (discardStop ..)
    | with_reducible exact BAct.of (Handlers.sendAction ..) (sendAction ..)
    | with_reducible exact BAct.of (Handlers.sendIgnored ..) (sendIgnored ..)
    | with_reducible exact BAct.of (Handlers.queueEntry ..) (queueEntry ..)
    | both_walk

/-- `kill` (62), from a kernel ready for default delivery: no target facts needed. -/
theorem kill {k raw answers cpu r} (old : SigkillDfl k) (ready : Files.DeliveryReady k)
    (ran : Syscalls.execute k 62 raw answers cpu = .ok r) : SigkillDfl r.kernel :=
  dispatch (handler := Kill.execute) old rfl (fun body => (killBody raw ⟨old, ready⟩ body).1) ran

/-! ## `fork` (57) -/

/-- `fork` (57): the new group copies its parent's signal table (`Forks.Made.actions`). -/
theorem fork {s : KernelState} {answers r} (mi : MachineInv s) (old : SigkillDfl s.external)
    (call : KernelData.PendingSyscall s.external pid1)
    (ran : Syscalls.execute s.external 57 (Engine.syscallArguments call.entry.context) answers
      (Engine.cpuInfo P) = .ok r) : SigkillDfl r.kernel := by
  obtain ⟨_, v, last, raw, eq, _⟩ := ForkRows.result_raw mi call.selected ran
  obtain ⟨parent, entry, proc, space, table, fs, caller, ph, process, vm, files, context, _⟩ :=
    fork_success_lookups raw
  rw [eq]
  rcases Forks.fork_run_storage call.selected caller ph process vm files context raw with
    ⟨same, _⟩ | ⟨n, child, group, made, _⟩
  · rw [same]; exact old
  · have parentDfl : (proc.action Signal.SIGKILL).handler = Signal.SIG_DFL := by
      simp only [KernelData.currentProcess?, caller, Option.bind_some] at process
      exact old _ _ process
    have groupDfl : (group.action Signal.SIGKILL).handler = Signal.SIG_DFL := by
      simpa only [Process.action, made.actions] using parentDfl
    exact (Keeps.insert s.external _ group groupDfl).trans (Keeps.of_processes made.groups) old

/-! ## The clock, `nanosleep`, `prlimit` -/

private theorem sleep {k ctx last out raw} (old : SigkillDfl k) (init : ctx.kernel = k)
    (run : (growingStacks (Time.Nanosleep.execute raw)).run ctx = .ok (out,last)) : SigkillDfl last.kernel := by
  have body : KernelKeeps SigkillDfl (Time.Nanosleep.execute raw) := by
    refine Files.NanosleepReturn.body_preserves _ (fun w => Act.block w) ?_ (fun h _ => Keeps.of_processes rfl h)
    exact Act.currentTask _
  exact Installs.retry_fields (P := SigkillDfl) (Q := SigkillDfl)
    (fun k id a n p kind h => Keeps.stackGrow k id a n p kind h) body (init ▸ old) run

private theorem clockBody (args : Time.ClockGettime.Arguments) :
    KernelKeeps SigkillDfl (Time.ClockGettime.execute args) := by
  have readTime (c : Clock) : KernelKeeps SigkillDfl (Time.readTime c) := by
    intro ctx last value prior ran
    obtain ⟨time,eq⟩ := Contracts.Sink.read_time_kernel ran
    rw [eq]
    exact Keeps.of_processes rfl prior
  have write (addr bytes full) : KernelKeeps SigkillDfl (writeUserBytes addr bytes full) :=
    Act.memory (fun ran => Procs.MemoryFrame.write ran)
  have clockRead (id : Nat) : KernelKeeps SigkillDfl
      ((privconst% LinuxUser.Syscalls.Time.ClockGettime LinuxUser.Syscalls.Time.ClockGettime.readClock) id) :=
    fun h ran => (privconst% ProvableZdr.Gate.Proof.Machine.ProcessClock ProvableZdr.Gate.Proof.Procs.read_clock) id ran ▸ h
  -- lean-x86: the reading is `Choice.read`, an optional leading `EINVAL`, then `readTime`.
  have choice (c : Clock) : KernelKeeps SigkillDfl (Time.ClockGettime.Choice.read c) := by
    unfold Time.ClockGettime.Choice.read readLeadingError?
    repeat' first
      | with_reducible apply readTime
      | with_reducible exact KernelKeeps.peekError
      | (apply KernelKeeps.discarded; exact KernelKeeps.answer)
      | ((try dsimp only) <;> first
        | with_reducible exact KernelKeeps.getState
        | with_reducible exact KernelKeeps.answer
        | with_reducible exact KernelKeeps.ret (base := SigkillDfl) _
        | with_reducible exact KernelKeeps.stop (base := SigkillDfl) _
        | with_reducible apply KernelKeeps.branch
        | with_reducible refine KernelKeeps.seq ?_ (fun _ => ?_)
        | split)
  unfold Time.ClockGettime.execute
  repeat' first
    | with_reducible apply readTime
    | with_reducible apply clockRead
    | with_reducible apply choice
    | with_reducible apply write
    | with_reducible exact Act.currentTask _
    | with_reducible exact Act.process _ _ (fun _ => rfl)
    | ((try dsimp only) <;> first
      | with_reducible exact KernelKeeps.task
      | with_reducible exact KernelKeeps.process
      | with_reducible exact KernelKeeps.getState
      | with_reducible exact KernelKeeps.answer
      | with_reducible exact KernelKeeps.ret (base := SigkillDfl) _
      | with_reducible exact KernelKeeps.stop (base := SigkillDfl) _
      | with_reducible apply KernelKeeps.branch
      | with_reducible refine KernelKeeps.seq ?_ (fun _ => ?_)
      | split)

/-- `clock_gettime` (228). -/
theorem clock {k raw answers cpu r} (old : SigkillDfl k)
    (ran : Syscalls.execute k 228 raw answers cpu = .ok r) : SigkillDfl r.kernel :=
  returning old (fun a => growingStacks (Time.ClockGettime.execute (.decode a))) rfl
    (fun run => Act.growing (clockBody _) old run) ran

/-- `prlimit64` (302) rewrites a limit map, never a signal table. -/
theorem prlimit {k raw answers cpu r} (old : SigkillDfl k)
    (ran : Syscalls.execute k 302 raw answers cpu = .ok r) : SigkillDfl r.kernel :=
  returning old (fun a => growingStacks (Prlimit64.execute (.decode a))) rfl
    (fun run => Act.growing (KernelFrame.prlimit_body (fun ok h => Keeps.copy ok h)
      (fun v pid _ _ h => Keeps.modifyProcess v pid _ (fun _ => rfl) h) _) old run) ran

/-! ## By caller -/

/-- PID 1's handlers. -/
theorem parent {s : KernelState} {answers r} (mi : MachineInv s)
    (old : SigkillDfl s.external) (call : KernelData.PendingSyscall s.external pid1)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) : SigkillDfl r.kernel := by
  obtain ⟨_,found,pending⟩ := pendingSyscall_lookup call
  obtain ⟨_,_,regs⟩ := mi.pid1Ctx.pending found pending
  have allowed := regs.1.allowed
  have ready := Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions
  simp only [List.mem_cons,List.not_mem_nil,or_false] at allowed
  rcases allowed with n | n | n | n | n | n | n | n | n | n | n | n | n | n | n | n
  all_goals first | exact ordinary mi old call (by rw [n]; decide) ran
                  | exact transfer mi old call (by rw [n]; decide) ran
                  | skip
  · rw [BitVec.eq_of_toNat_eq (y := 42#64) n] at ran
    exact dispatch (handler := fun a => growingStacks (Socket.Connect.execute (.decode a))) old rfl
      (fun body => retrying old mi.sockets ready mi.pid1.noKvm (connect _) rfl body) ran
  · exact fork mi old call ((BitVec.eq_of_toNat_eq (y := 57#64) n) ▸ ran)
  · rw [BitVec.eq_of_toNat_eq (y := 61#64) n] at ran
    exact dispatch (handler := fun a => growingStacks (Wait4.execute a)) old rfl
      (fun body => retrying old mi.sockets ready mi.pid1.noKvm (wait _) rfl body) ran
  · exact kill old ready ((BitVec.eq_of_toNat_eq (y := 62#64) n) ▸ ran)
  · exact clock old ((BitVec.eq_of_toNat_eq (y := 228#64) n) ▸ ran)
  · rw [BitVec.eq_of_toNat_eq (y := 230#64) n] at ran
    exact dispatch (handler := fun a => growingStacks (Time.Nanosleep.execute (.decode a))) old rfl
      (sleep old rfl) ran

/-- A child's handlers. Its `execve` and `exit_group` come in as hypotheses. -/
theorem child {s : KernelState} {tid answers r} (mi : MachineInv s) (old : SigkillDfl s.external)
    (call : KernelData.PendingSyscall s.external tid) (off : tid ≠ pid1)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r)
    (exec : Engine.syscallNumber call.entry.context = 59 → SigkillDfl r.kernel)
    (exits : Engine.syscallNumber call.entry.context = 231 → SigkillDfl r.kernel) : SigkillDfl r.kernel := by
  have census : ∀ n ∈ childGateNumbers ++ Llama2c.allowedNumbers,
      n ∈ [2,3,8,9,10,11,12,16,33,34,41,117,119,158,218,293,318] ∨
      n ∈ [0,1,19,20] ∨ n = 228 ∨ n = 302 ∨ n = 59 ∨ n = 231 := by decide
  rcases census _ (mi.childCalls.pending_number off call) with other | io | clock_ | limit | exec_ | stop
  · exact ordinary mi old call other ran
  · exact transfer mi old call io ran
  · exact clock old ((BitVec.eq_of_toNat_eq (y := 228#64) clock_) ▸ ran)
  · exact prlimit old ((BitVec.eq_of_toNat_eq (y := 302#64) limit) ▸ ran)
  · exact exec (BitVec.eq_of_toNat_eq exec_)
  · exact exits (BitVec.eq_of_toNat_eq stop)

end Dfl

end ProvableZdr.Gate.Proof.KfSigkill
