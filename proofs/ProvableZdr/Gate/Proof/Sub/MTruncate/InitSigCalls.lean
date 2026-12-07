import ProvableZdr.Gate.Proof.Sub.MTruncate.InitSigFrame
import ProvableZdr.Gate.Proof.Sub.KfFields.LimitParentCalls
import ProvableZdr.Gate.Proof.Machine.KernelFrame.LimitChange

/-! G5, the handlers: a pending call's handler keeps init's empty signal table.

The walk is the limit walk (`ExecLimits.parent`, `ExecLimits.child_raw`) for this property:
the handlers that keep the whole process table (`ExecLimits.ordinary_groups`), the transfers
(`TaskIO.dispatch`), the gate waits (`RetryWalk`, `TaskRetry.doWait`), PID 1's `kill`, the clock,
`nanosleep` and `prlimit`. Fork, a child's `execve` and its `exit_group` come in as hypotheses: the
reply frame and `InitSigExec` supply them. -/

namespace ProvableZdr.Gate.Proof.Sub.MTruncate.InitSig
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open Files.WriteActions (KernelKeeps)

/-! ## The generic walks' rules -/

instance : Sub.KfFields.RetryWalk.Property InitEmpty where
  tables h _ _ _ _ _ groups := Keeps.of_processes groups h
  task h _ _ _ _ := Keeps.setTask _ _ _ h
  stores h edits := Keeps.memory (Procs.MemoryFrame.of_stores edits) h
  queue id _ h := Keeps.modifyTask _ id _ h
  fatal pid proc status members h := Keeps.groupExit _ pid proc status members h
  reap gone parent _ h := Keeps.modifyProcess _ parent _ (fun _ => rfl) (Keeps.reap _ gone h)
  grow _ h := Keeps.stackGrow _ _ _ _ _ _ h

instance : Sub.KfFields.TaskIO.Edits InitEmpty where
  tables h _ _ _ _ groups := Keeps.of_processes groups h
  sync {k} id h := Keeps.of_processes (Handlers.syncFile k id).processes h

/-! ## Handlers -/

/-- The handlers that keep the whole process table. -/
theorem ordinary {s : KernelState} {tid answers r} (mi : MachineInv s) (old : InitEmpty s.external)
    (call : KernelData.PendingSyscall s.external tid)
    (member : (Engine.syscallNumber call.entry.context).toNat ∈ [2,3,8,9,10,11,12,16,33,34,41,117,119,158,218,293,318])
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) :
    InitEmpty r.kernel :=
  Keeps.of_processes (Sub.KfFields.ExecLimits.ordinary_groups mi call member ran) old

/-- `read`, `write`, `readv`, `writev`. -/
theorem transfer {s : KernelState} {tid answers r} (mi : MachineInv s) (old : InitEmpty s.external)
    (call : KernelData.PendingSyscall s.external tid)
    (member : (Engine.syscallNumber call.entry.context).toNat ∈ [0,1,19,20])
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) :
    InitEmpty r.kernel :=
  Sub.KfFields.TaskIO.dispatch mi old call member ran

private theorem retrying {k : KernelData} {α} {op : SysM α} (old : InitEmpty k) (sockets : OnlyVsockSockets k)
    (ready : Files.DeliveryReady k) (free : VM.NoKvm k) (keeps : Sub.KfFields.RetryWalk.Keeps InitEmpty op)
    {ctx last out} (init : ctx.kernel = k) (ran : (growingStacks op).run ctx = .ok (out,last)) :
    InitEmpty last.kernel := by
  apply KernelFrame.stack_retries (Q := fun _ u => InitEmpty u) _ ran
  intro c next out g body
  have start : Sub.KfFields.RetryWalk.State InitEmpty ctx.kernel := by
    rw [init]; exact ⟨old,ready,free,sockets⟩
  have raised : Sub.KfFields.RetryWalk.State InitEmpty c.kernel := g.induct_state start fun _ id a n m hit prev => by
    have later := Sub.KfFields.RetryWalk.BodyEdits.grow (F := InitEmpty) hit prev.1
    unfold StackGrowth.grow at later ⊢
    split at later <;> rename_i eq <;> simp only [eq,ite_true] <;>
      exact ⟨later,⟨prev.2.1.root,prev.2.1.init,prev.2.1.actions⟩,⟨prev.2.2.1.files,prev.2.2.1.vms⟩,prev.2.2.2⟩
  exact (keeps raised body).1

private theorem wait (raw : RawArguments) : Sub.KfFields.RetryWalk.Keeps InitEmpty (Wait4.execute raw) := by
  unfold Wait4.execute
  repeat' (try dsimp only) <;> (try simp only [pure_bind]) <;> first
    | with_reducible exact Sub.KfFields.TaskRetry.doWait _ _ _ _
    | with_reducible apply KernelKeeps.ret (base := Sub.KfFields.RetryWalk.State InitEmpty)
    | with_reducible apply KernelKeeps.stop (base := Sub.KfFields.RetryWalk.State InitEmpty)
    | with_reducible refine KernelKeeps.seq (KernelKeeps.stop _) (fun _ => ?_)
    | split

private theorem connect (args : Socket.Connect.Arguments) :
    Sub.KfFields.RetryWalk.Keeps InitEmpty (Socket.Connect.execute args) := by
  intro c last out held ran
  apply Procs.ConnectCall.body_preserves (S := Sub.KfFields.RetryWalk.State InitEmpty)
    (Q := fun _ u => Sub.KfFields.RetryWalk.State InitEmpty u)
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

private theorem kill {k u : KernelData} {group tid} (old : InitEmpty k)
    (effect : Contracts.Sink.ChildKillEffect k group tid u) : InitEmpty u := by
  have wake := Keeps.wake k group tid Signal.SIGKILL old
  cases effect with
  | unchanged => exact old
  | queued q _ => exact Keeps.modifyProcess _ _ _ (fun _ => rfl) wake
  | committed q =>
    exact Keeps.modifyProcess _ _ _ (fun _ => rfl) (Keeps.modifyProcess _ _ _ (fun _ => rfl) wake)

private theorem sleep {k ctx last out raw} (old : InitEmpty k) (init : ctx.kernel = k)
    (run : (growingStacks (Time.Nanosleep.execute raw)).run ctx = .ok (out,last)) : InitEmpty last.kernel := by
  have body : KernelKeeps InitEmpty (Time.Nanosleep.execute raw) := by
    refine Files.NanosleepReturn.body_preserves _ (fun w => Held.block w) ?_ (fun h _ => Keeps.of_processes rfl h)
    exact Held.currentTask _
  exact Installs.retry_fields (P := InitEmpty) (Q := InitEmpty)
    (fun k id a n p kind h => Keeps.stackGrow k id a n p kind h) body (init ▸ old) run

private theorem clockBody (args : Time.ClockGettime.Arguments) :
    KernelKeeps InitEmpty (Time.ClockGettime.execute args) := by
  have readTime (c : Clock) : KernelKeeps InitEmpty (Time.readTime c) := by
    intro ctx last value prior ran
    obtain ⟨time,eq⟩ := Contracts.Sink.read_time_kernel ran
    rw [eq]
    exact Keeps.of_processes rfl prior
  have write (addr bytes full) : KernelKeeps InitEmpty (writeUserBytes addr bytes full) :=
    Held.memory (fun ran => Procs.MemoryFrame.write ran)
  have clockRead (id : Nat) : KernelKeeps InitEmpty
      ((privconst% LinuxUser.Syscalls.Time.ClockGettime LinuxUser.Syscalls.Time.ClockGettime.readClock) id) :=
    fun h ran => (privconst% ProvableZdr.Gate.Proof.Machine.ProcessClock ProvableZdr.Gate.Proof.Procs.read_clock) id ran ▸ h
  -- lean-x86: the reading is `Choice.read`, an optional leading `EINVAL` answer and then
  -- `readTime`.
  have choice (c : Clock) : KernelKeeps InitEmpty (Time.ClockGettime.Choice.read c) := by
    unfold Time.ClockGettime.Choice.read readLeadingError?
    repeat' first
      | with_reducible apply readTime
      | with_reducible apply KernelKeeps.discarded
      | ((try dsimp only) <;> first
        | with_reducible exact KernelKeeps.peekError
        | with_reducible exact KernelKeeps.answer
        | with_reducible exact KernelKeeps.ret (base := InitEmpty) _
        | with_reducible exact KernelKeeps.stop (base := InitEmpty) _
        | with_reducible apply KernelKeeps.branch
        | with_reducible refine KernelKeeps.seq ?_ (fun _ => ?_)
        | split)
  unfold Time.ClockGettime.execute
  repeat' first
    | with_reducible apply readTime
    | with_reducible apply choice
    | with_reducible apply clockRead
    | with_reducible apply write
    | with_reducible exact Held.currentTask _
    | with_reducible exact Held.process _ _ (fun _ => rfl)
    | ((try dsimp only) <;> first
      | with_reducible exact KernelKeeps.task
      | with_reducible exact KernelKeeps.process
      | with_reducible exact KernelKeeps.getState
      | with_reducible exact KernelKeeps.answer
      | with_reducible exact KernelKeeps.ret (base := InitEmpty) _
      | with_reducible exact KernelKeeps.stop (base := InitEmpty) _
      | with_reducible apply KernelKeeps.branch
      | with_reducible refine KernelKeeps.seq ?_ (fun _ => ?_)
      | split)

/-- `clock_gettime` (228). -/
theorem clock {k raw answers cpu r} (old : InitEmpty k)
    (ran : Syscalls.execute k 228 raw answers cpu = .ok r) : InitEmpty r.kernel :=
  returning old (fun a => growingStacks (Time.ClockGettime.execute (.decode a))) rfl
    (fun run => Held.growing (clockBody _) old run) ran

/-- `prlimit64` (302) rewrites a limit map, never a signal table. -/
theorem prlimit {k raw answers cpu r} (old : InitEmpty k)
    (ran : Syscalls.execute k 302 raw answers cpu = .ok r) : InitEmpty r.kernel :=
  returning old (fun a => growingStacks (Prlimit64.execute (.decode a))) rfl
    (fun run => Held.growing (KernelFrame.prlimit_body (fun ok h => Keeps.copy ok h)
      (fun v pid _ _ h => Keeps.modifyProcess v pid _ (fun _ => rfl) h) _) old run) ran

/-- PID 1's handlers. Its fork comes in as a hypothesis (the reply frame's `ForkRows.Frame`). -/
theorem parent {h s w answers r} (inv : Invariant installed h s w) (mi : MachineInv s)
    (old : InitEmpty s.external) (call : KernelData.PendingSyscall s.external pid1)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r)
    (fork : Engine.syscallNumber call.entry.context = 57 → InitEmpty r.kernel) : InitEmpty r.kernel := by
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
  · exact fork (BitVec.eq_of_toNat_eq n)
  · rw [BitVec.eq_of_toNat_eq (y := 61#64) n] at ran
    exact dispatch (handler := fun a => growingStacks (Wait4.execute a)) old rfl
      (fun body => retrying old mi.sockets ready mi.pid1.noKvm (wait _) rfl body) ran
  · have nr := BitVec.eq_of_toNat_eq (y := 62#64) n
    exact dispatch (handler := Kill.execute) old rfl (fun body => by
      obtain ⟨_,_,effect⟩ := Procs.KillCall.handlerEffect inv call nr body
      exact kill old effect) (nr ▸ ran)
  · exact clock old ((BitVec.eq_of_toNat_eq (y := 228#64) n) ▸ ran)
  · rw [BitVec.eq_of_toNat_eq (y := 230#64) n] at ran
    exact dispatch (handler := fun a => growingStacks (Time.Nanosleep.execute (.decode a))) old rfl
      (sleep old rfl) ran

/-- A child's handlers. Its `execve` and `exit_group` come in as hypotheses. -/
theorem child {s : KernelState} {tid answers r} (mi : MachineInv s) (old : InitEmpty s.external)
    (call : KernelData.PendingSyscall s.external tid) (off : tid ≠ pid1)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r)
    (exec : Engine.syscallNumber call.entry.context = 59 → InitEmpty r.kernel)
    (exits : Engine.syscallNumber call.entry.context = 231 → InitEmpty r.kernel) : InitEmpty r.kernel := by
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

end ProvableZdr.Gate.Proof.Sub.MTruncate.InitSig
