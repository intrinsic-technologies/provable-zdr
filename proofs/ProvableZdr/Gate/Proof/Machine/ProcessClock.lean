import ProvableZdr.Gate.Proof.Machine.ProcessGroups

namespace ProvableZdr.Gate.Proof.Procs
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls
open Files.WriteActions.KernelKeeps

private theorem read_clock (id : Nat) : Walk.Reads
    ((privconst% LinuxUser.Syscalls.Time.ClockGettime LinuxUser.Syscalls.Time.ClockGettime.readClock) id) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Time.ClockGettime `LinuxUser.Syscalls.Time.ClockGettime.readClock))))
  have proc : Walk.Reads getProcess := by unfold getProcess; repeat' reads_step
  repeat' first | with_reducible exact proc | with_reducible exact Walk.Reads.current | with_reducible exact Walk.Reads.task | reads_step

theorem clock_body_of_writes {property : KernelData → Prop} (args : Time.ClockGettime.Arguments)
    (readTime : ∀ clock, Files.WriteActions.KernelKeeps property (Time.readTime clock))
    (write : ∀ addr bytes full, Files.WriteActions.KernelKeeps property (writeUserBytes addr bytes full))
    (account : ∀ {k} pid f, property k → (∀ p, ProcStaged (f p) p) →
      (∀ p, (f p).signalActions = p.signalActions) → property (k.modifyProcess pid f))
    (sample : ∀ v : Option Nat, Files.WriteActions.KernelKeeps property
      (modifyCurrentTask fun t => {t with processCpuSample := v})) :
    Files.WriteActions.KernelKeeps property (Time.ClockGettime.execute args) := by
  have clockRead (id : Nat) : Files.WriteActions.KernelKeeps property
      ((privconst% LinuxUser.Syscalls.Time.ClockGettime LinuxUser.Syscalls.Time.ClockGettime.readClock) id) :=
    fun h ran => read_clock id ran ▸ h
  have accounting (pid : ProcessId) (f : Process → Process) (rows : ∀ p, ProcStaged (f p) p)
      (actions : ∀ p, (f p).signalActions = p.signalActions) :
      Files.WriteActions.KernelKeeps property (modifyKernel fun k => k.modifyProcess pid f) := by
    rintro _ _ _ h ⟨⟩; exact account _ _ h rows actions
  -- lean-x86: the reading is `Choice.read`, an optional leading `EINVAL`, then `readTime`.
  have choice (clock : Clock) : Files.WriteActions.KernelKeeps property (Time.ClockGettime.Choice.read clock) := by
    have discardAnswer : Files.WriteActions.KernelKeeps property (discard readAnswer : SysM PUnit) := by
      rintro ⟨u,answers,events,failed,cpu⟩ _ _ prior ran
      cases answers <;> cases ran; exact prior
    unfold Time.ClockGettime.Choice.read readLeadingError?
    repeat' first
      | with_reducible apply readTime
      | with_reducible exact peekError
      | exact discardAnswer
      | ((try dsimp only) <;> first
        | with_reducible exact getState
        | with_reducible exact answer
        | with_reducible apply ret
        | with_reducible apply stop
        | with_reducible apply branch
        | with_reducible refine seq ?_ (fun _ => ?_)
        | split)
  unfold Time.ClockGettime.execute
  repeat' first
    | with_reducible apply readTime
    | with_reducible apply clockRead
    | with_reducible apply choice
    | with_reducible apply write
    | with_reducible exact sample _
    | (with_reducible apply accounting <;> intro <;> first | exact ⟨⟨rfl, rfl, id, id⟩, rfl, rfl⟩ | rfl)
    | ((try dsimp only) <;> first
      | with_reducible exact task
      | with_reducible exact process
      | with_reducible exact getState
      | with_reducible exact answer
      | with_reducible apply ret
      | with_reducible apply stop
      | with_reducible apply branch
      | with_reducible refine seq ?_ (fun _ => ?_)
      | split)

/-- The clock handler copies the timespec, accounts CPU time in a process,
and may update the current task's CPU sample. -/
theorem clock_body_preserves {property : KernelData → Prop} (args : Time.ClockGettime.Arguments)
    (memory : ∀ {k u}, property k → MemoryFrame k u → property u)
    (account : ∀ {k} pid f, property k → (∀ p, ProcStaged (f p) p) →
      (∀ p, (f p).signalActions = p.signalActions) → property (k.modifyProcess pid f))
    (sample : ∀ v : Option Nat, Files.WriteActions.KernelKeeps property
      (modifyCurrentTask fun t => {t with processCpuSample := v})) :
    Files.WriteActions.KernelKeeps property (Time.ClockGettime.execute args) := by
  refine clock_body_of_writes (property := property) args ?_ ?_ @account sample
  · intro clock ctx last v h ran
    obtain ⟨time, kernel⟩ := Contracts.Sink.read_time_kernel ran
    exact kernel ▸ memory h (.update _ _ time rfl)
  · intro addr bytes full ctx next value h ran
    exact memory h (.write ran)

private theorem clock_body (child : Option Tid) (args : Time.ClockGettime.Arguments) :
    StateAction child (Time.ClockGettime.execute args) :=
  clock_body_preserves args (fun h frame => h.memory frame)
    (fun pid f h rows actions => h.modifyProcess pid f rows actions)
    (fun v => StateAction.modifyTask (fun t => {t with processCpuSample := v})
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl))

/-- Timespec writes and CPU-clock accounting preserve the process field through reply completion. -/
theorem clock_completed {s u : KernelState} {tid raw answers r es child}
    (mi : MachineInv s) (old : Facts s.external child)
    (ran : Syscalls.execute s.external 228 raw answers (Engine.cpuInfo P) = .ok r)
    (done_ : Engine.completeSyscall P s tid r = .next u es) : Facts u.external child := by
  apply HandlerResult.complete _ done_
  exact Handles.dispatch (handler := Handler.returning fun raw => growingStacks (Time.ClockGettime.execute
    (Time.ClockGettime.Arguments.decode raw))) (.of_machine mi old) rfl
    (Handles.returning (StateAction.growing (clock_body child _))) ran

end ProvableZdr.Gate.Proof.Procs
