import ProvableZdr.Gate.Proof.Sub.MTruncate.SurviveRun
import ProvableZdr.Gate.Proof.Machine.Fields.MasksReplyDevices
import ProvableZdr.Gate.Proof.Machine.Fields.MasksReplyArch

/-! Process survival through a syscall handler, for the handlers whose table frames are known.

`Held q act` is `KernelKeeps` for the unary property "process `q` is in the table". The walk
follows the signal-mask walk (`MaskSteps.simple_rows` and its neighbours): the same dispatch-level
table and setter frames, read through `Keeps`. -/

namespace ProvableZdr.Gate.Proof.Sub.MTruncate.Survive
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls

/-- Process `q` is in the kernel's table. -/
abbrev Present (q : ProcessId) (k : KernelData) : Prop := q ∈ k.processes

/-- Every successful run of the action keeps process `q`, from a kernel that has it. -/
abbrev Held (q : ProcessId) {α : Type} (act : SysM α) := Files.WriteActions.KernelKeeps (Present q) act

theorem Keeps.stackGrow (q : ProcessId) (k : KernelData) (id start count perm kind) :
    Keeps q k (StackGrowth.grow k id start count perm kind) := by
  apply Keeps.of_processes
  unfold StackGrowth.grow
  split <;> rfl

namespace Held
variable {q : ProcessId}

theorem read {α : Type} {act : SysM α} (reads : Walk.Reads act) : Held q act :=
  fun h ran => reads ran ▸ h

theorem setter {α : Type} {act : SysM α} (r : SetterFrame.Action act) : Held q act :=
  fun h ran => Keeps.of_setter (r ran) h

theorem memory {α : Type} {act : SysM α}
    (frame : ∀ {c last out}, act.run c = .ok (out,last) → Procs.MemoryFrame c.kernel last.kernel) : Held q act := by
  have keep : ∀ {k u : KernelData}, Procs.MemoryFrame k u → Present q k → Present q u := by
    intro k u m old
    cases m
    exact old
  intro c last out h ran
  exact keep (frame ran) h

theorem loop {α β : Type} (xs : List α) (z : β) (f : α → β → SysM (ForInStep β))
    (each : ∀ x a, Held q (f x a)) : Held q (forIn xs z f) := by
  induction xs generalizing z with
  | nil => exact Files.WriteActions.KernelKeeps.ret (base := Present q) z
  | cons x xs ih =>
    rw [List.forIn_cons]
    apply Files.WriteActions.KernelKeeps.seq (base := Present q) (each x z)
    rintro (_ | _) <;> first | exact Files.WriteActions.KernelKeeps.ret _ | exact ih _

theorem range {β : Type} (r : Std.Legacy.Range) (z : β) (f : Nat → β → SysM (ForInStep β))
    (each : ∀ i a, Held q (f i a)) : Held q (forIn r z f) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  exact loop _ z f each

theorem block (w : Wait) : Held q (Syscalls.block w) := by
  intro c last out h ran
  obtain ⟨_, id, t, e, selected, found, phase, eq⟩ := Contracts.Attempt.block_run_frame ran
  rw [eq]
  exact Keeps.setTask q _ _ _ h

theorem currentTask (f : Task → Task) : Held q (modifyCurrentTask f) := by
  intro c last out h ran
  obtain ⟨tid, t, _, row, eq⟩ := run_modifyCurrentTask ran
  rw [eq]
  exact Keeps.setTask q _ _ _ h

theorem current : Held q getCurrent := by
  intro c l v h r
  obtain ⟨rfl, _⟩ := run_getCurrent r
  exact h

theorem process (pid : ProcessId) (f : Process → Process) :
    Held q (modifyKernel fun k => k.modifyProcess pid f) := by
  rintro c _ _ h ⟨⟩
  exact Keeps.modifyProcess q _ _ _ h

theorem growing {α : Type} {op : SysM α} (body : Held q op) : Held q (growingStacks op) :=
  fun h run => Contracts.Sink.growing_stacks_preserves op (Present q) (Present q)
    (fun _ _ _ old r => body old r) (fun k a b c d e old => Keeps.stackGrow q k a b c d e old) h run

theorem mapped {α β : Type} (f : α → β) {a : SysM α} (h : Held q a) : Held q (f <$> a) := by
  intro c last out pre ran
  rw [← bind_pure_comp] at ran
  obtain ⟨_, mid, first, rest⟩ := run_bind_ok ran
  cases rest
  exact h pre first

end Held

macro "survive_keep_walk" : tactic => `(tactic| (try dsimp only) <;> first
  | with_reducible exact Held.read Walk.Reads.getState
  | with_reducible exact Held.read Walk.Reads.task
  | with_reducible exact Held.read Walk.Reads.answer
  | with_reducible apply Files.WriteActions.KernelKeeps.ret
  | with_reducible apply Files.WriteActions.KernelKeeps.stop
  | with_reducible apply Files.WriteActions.KernelKeeps.branch
  | with_reducible refine Files.WriteActions.KernelKeeps.seq ?_ (fun _ => ?_)
  | with_reducible refine Held.loop _ _ _ (fun _ _ => ?_)
  | with_reducible refine Held.range _ _ _ (fun _ _ => ?_)
  | split)

/-- A catalog dispatch: the driver sweep after the handler keeps every process. -/
theorem dispatch {q : ProcessId} {k nr raw answers cpu r handler} (old : Present q k)
    (which : catalog.lookup nr = some handler)
    (body : ∀ {last out}, (handler raw).run {kernel := k, answers, cpu} = .ok (out,last) → Present q last.kernel)
    (ran : Syscalls.execute k nr raw answers cpu = .ok r) : Present q r.kernel :=
  (Walk.dispatch_rel (R := Present q) (post := fun _ => True) which (fun run => ⟨body run, trivial⟩)
    (fun m quiet => Keeps.of_quiet quiet m) ran).1

theorem returning {q : ProcessId} {k nr raw answers cpu r} (old : Present q k)
    (op : RawArguments → SysM (BitVec 64)) (which : catalog.lookup nr = some (Handler.returning op))
    (body : ∀ {last out}, (op raw).run {kernel := k, answers, cpu} = .ok (out,last) → Present q last.kernel)
    (ran : Syscalls.execute k nr raw answers cpu = .ok r) : Present q r.kernel := by
  apply dispatch old which _ ran
  intro last out run
  obtain ⟨_, accepted, _⟩ := Walk.returning_run run
  exact body accepted

private theorem clearTid {q : ProcessId} (a : BitVec 64) : Held q (SetTidAddress.execute a) := by
  unfold SetTidAddress.execute
  repeat' first
    | with_reducible exact Held.current
    | with_reducible exact Held.currentTask _
    | survive_keep_walk

/-- The scalar handlers and the descriptor allocators keep every process. -/
theorem simple {q : ProcessId} {k nr raw answers cpu r} (m : Present q k) (sockets : OnlyVsockSockets k)
    (member : nr.toNat ∈ [2,3,8,9,10,11,12,33,34,42,117,119,218,230,293,302,318])
    (ran : Syscalls.execute k nr raw answers cpu = .ok r) : Present q r.kernel := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · rw [show nr = 2 from BitVec.eq_of_toNat_eq h] at ran
    obtain ⟨_,_,_,groups,_⟩ := Files.open_dispatch_process_tables ran
    exact Keeps.of_processes groups m
  · rw [show nr = 3 from BitVec.eq_of_toNat_eq h] at ran
    have eq := (ProcOpen.close_dispatch_frames sockets ran).1
    exact Keeps.of_processes (congrArg (fun x => x.1.1) eq) m
  · rw [show nr = 8 from BitVec.eq_of_toNat_eq h] at ran
    exact Keeps.of_setter (SetterFrame.Seek.dispatch_all ran).1 m
  · rw [show nr = 9 from BitVec.eq_of_toNat_eq h] at ran
    exact Keeps.of_setter (SetterFrame.MmapCall.dispatch ran).1 m
  · rw [show nr = 10 from BitVec.eq_of_toNat_eq h] at ran
    exact Keeps.of_setter (SetterFrame.VirtualMemory.dispatch (.inl rfl) ran).1 m
  · rw [show nr = 11 from BitVec.eq_of_toNat_eq h] at ran
    exact Keeps.of_setter (SetterFrame.VirtualMemory.dispatch (.inr (.inl rfl)) ran).1 m
  · rw [show nr = 12 from BitVec.eq_of_toNat_eq h] at ran
    exact Keeps.of_setter (SetterFrame.VirtualMemory.dispatch (.inr (.inr rfl)) ran).1 m
  · rw [show nr = 33 from BitVec.eq_of_toNat_eq h] at ran
    apply Keeps.of_setter (dup2_dispatch_from_placement ?_ sockets ran).1 m
    intro c last v accepted
    rcases Installs.dup2_run _ accepted with same | ⟨table, caller, descriptor, _, _, _, how⟩
    · exact .inl same
    · exact .inr ⟨_,_,_,how⟩
  · rw [show nr = 34 from BitVec.eq_of_toNat_eq h] at ran
    exact dispatch m (handler := fun _ => Pause.execute) rfl (fun r => Held.block _ m r) ran
  · rw [show nr = 42 from BitVec.eq_of_toNat_eq h] at ran
    exact Keeps.of_setter (SetterFrame.VsockCall.dispatch sockets ran) m
  · rw [show nr = 117 from BitVec.eq_of_toNat_eq h] at ran
    obtain ⟨groups,_,_⟩ := CredentialFrame.dispatch (.inl rfl) ran
    exact Keeps.of_processes (congrArg Prod.fst groups) m
  · rw [show nr = 119 from BitVec.eq_of_toNat_eq h] at ran
    obtain ⟨groups,_,_⟩ := CredentialFrame.dispatch (.inr rfl) ran
    exact Keeps.of_processes (congrArg Prod.fst groups) m
  · rw [show nr = 218 from BitVec.eq_of_toNat_eq h] at ran
    exact returning m (fun a => SetTidAddress.execute a.arg1) rfl (fun r => clearTid _ m r) ran
  · rw [show nr = 230 from BitVec.eq_of_toNat_eq h] at ran
    exact Keeps.of_setter (SetterFrame.SleepCall.dispatch ran) m
  · rw [show nr = 293 from BitVec.eq_of_toNat_eq h] at ran
    exact Keeps.of_setter (SetterFrame.PipeCreate.dispatch ran).1 m
  · rw [show nr = 302 from BitVec.eq_of_toNat_eq h] at ran
    exact Keeps.of_setter (SetterFrame.prlimit ran).1 m
  · rw [show nr = 318 from BitVec.eq_of_toNat_eq h] at ran
    exact Keeps.of_setter (SetterFrame.Random.dispatch ran).1 m

theorem clock {q : ProcessId} {k raw answers cpu r} (m : Present q k)
    (ran : Syscalls.execute k 228 raw answers cpu = .ok r) : Present q r.kernel := by
  have read (n) : Held q ((privconst% LinuxUser.Syscalls.Time.ClockGettime LinuxUser.Syscalls.Time.ClockGettime.readClock) n) := by
    run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
      `LinuxUser.Syscalls.Time.ClockGettime `LinuxUser.Syscalls.Time.ClockGettime.readClock))))
    repeat' first
      | with_reducible exact Files.WriteActions.KernelKeeps.current
      | with_reducible exact Files.WriteActions.KernelKeeps.process
      | with_reducible exact Files.WriteActions.KernelKeeps.task
      | survive_keep_walk
  have time (clock : Clock) : Held q (Time.readTime clock) := fun m run =>
    Keeps.of_setter ((privconst% ProvableZdr.Gate.Proof.ProcFrames ProvableZdr.Gate.Proof.SetterFrame.ClockRead.time) _ run) m
  have bytes (a b f) : Held q (writeUserBytes a b f) := Held.memory (fun run => Procs.MemoryFrame.write run)
  -- lean-x86: the reading is `Choice.read`, an optional leading `EINVAL`, then `readTime`.
  have choice (cl : Clock) : Held q (Time.ClockGettime.Choice.read cl) := by
    have discardAnswer : Held q (discard readAnswer : SysM PUnit) := by
      rintro ⟨u,answers,events,failed,cpu⟩ _ _ prior ran
      cases answers <;> cases ran; exact prior
    unfold Time.ClockGettime.Choice.read readLeadingError?
    repeat' first
      | with_reducible apply time
      | with_reducible exact Files.WriteActions.KernelKeeps.peekError
      | exact discardAnswer
      | with_reducible exact Files.WriteActions.KernelKeeps.answer
      | with_reducible exact Files.WriteActions.KernelKeeps.getState
      | survive_keep_walk
  have body (a : Time.ClockGettime.Arguments) : Held q (Time.ClockGettime.execute a) := by
    unfold Time.ClockGettime.execute
    repeat' first
      | with_reducible apply read
      | with_reducible apply choice
      | with_reducible apply time
      | with_reducible apply bytes
      | with_reducible exact Held.process _ _
      | with_reducible exact Held.currentTask _
      | with_reducible exact Files.WriteActions.KernelKeeps.process
      | with_reducible exact Files.WriteActions.KernelKeeps.task
      | with_reducible exact Files.WriteActions.KernelKeeps.answer
      | with_reducible exact Files.WriteActions.KernelKeeps.getState
      | survive_keep_walk
  exact returning m (fun a => growingStacks (Time.ClockGettime.execute (.decode a))) rfl
    (fun run => Held.growing (body _) m run) ran

theorem socket {q : ProcessId} {k raw answers cpu r} (m : Present q k)
    (ran : Syscalls.execute k 41 raw answers cpu = .ok r) : Present q r.kernel :=
  returning m (fun a => Socket.Create.execute (.decode a)) rfl
    (fun run => Installs.socket_preserves (Present q) (fun _ _ _ h => h)
      (fun _ _ _ _ _ _ _ h => h) _ m run) ran

/-- Setting the caller's FS base keeps every process. -/
theorem arch {s : KernelState} {tid answers r} {q : ProcessId} (mi : MachineInv s) (m : Present q s.external)
    (call : KernelData.PendingSyscall s.external tid) (number : Engine.syscallNumber call.entry.context = 158)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) :
    Present q r.kernel := by
  obtain ⟨_, rfl | rfl⟩ := Procs.arch_result mi call number ran
  · exact m
  · exact Keeps.setTask q _ _ _ m

end ProvableZdr.Gate.Proof.Sub.MTruncate.Survive
