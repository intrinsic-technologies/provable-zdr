import ProvableZdr.Gate.Proof.Sub.KfSigkill.FatalGood

/-! # `ConditionalStep` through the scalar handlers, `wait4`, the descriptor allocators and the devices

Copy of the parent's `ReplyCurrentSimple.lean` (a copy of `PubSimple.lean`, after
`MaskSteps.simple_rows`, `clock_rows`, `socket_rows`, `ioctl_rows`, `arch_rows`) with
`ConditionalStep L tid base` in place of `ResumeKillStep tid base`. -/

namespace ProvableZdr.Gate.Proof.KfSigkill
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls LinuxUserProofs Walk Transfers

/-- Table and signal-view frames for the scalar handlers, wait4 and the descriptor allocators. -/
theorem simple_g {L : ExitConditions} {tid : Tid} {base k : KernelData} {nr raw answers cpu r} (m : ConditionalStep L tid base k)
    (sockets : OnlyVsockSockets k)
    (member : nr.toNat ∈ [2,3,8,9,10,11,12,33,34,42,61,117,119,218,230,293,302,318])
    (ran : Syscalls.execute k nr raw answers cpu = .ok r) : ConditionalStep L tid base r.kernel := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · rw [show nr = 2 from BitVec.eq_of_toNat_eq h] at ran
    obtain ⟨tasks,_,_,groups,_⟩ := Files.open_dispatch_process_tables ran
    exact m.trans (.tables tasks groups)
  · rw [show nr = 3 from BitVec.eq_of_toNat_eq h] at ran
    have eq := (ProcOpen.close_dispatch_frames sockets ran).1
    exact m.trans (.tables (congrArg Prod.snd eq) (congrArg (fun x => x.1.1) eq))
  · rw [show nr = 8 from BitVec.eq_of_toNat_eq h] at ran
    exact m.trans (.setter (SetterFrame.Seek.dispatch_all ran).1)
  · rw [show nr = 9 from BitVec.eq_of_toNat_eq h] at ran
    exact m.trans (.setter (SetterFrame.MmapCall.dispatch ran).1)
  · rw [show nr = 10 from BitVec.eq_of_toNat_eq h] at ran
    exact m.trans (.setter (SetterFrame.VirtualMemory.dispatch (.inl rfl) ran).1)
  · rw [show nr = 11 from BitVec.eq_of_toNat_eq h] at ran
    exact m.trans (.setter (SetterFrame.VirtualMemory.dispatch (.inr (.inl rfl)) ran).1)
  · rw [show nr = 12 from BitVec.eq_of_toNat_eq h] at ran
    exact m.trans (.setter (SetterFrame.VirtualMemory.dispatch (.inr (.inr rfl)) ran).1)
  · rw [show nr = 33 from BitVec.eq_of_toNat_eq h] at ran
    apply m.trans (.setter (dup2_dispatch_from_placement ?_ sockets ran).1)
    intro c last v accepted
    rcases Installs.dup2_run _ accepted with same | ⟨table, caller, descriptor, _, _, _, how⟩
    · exact .inl same
    · exact .inr ⟨_,_,_,how⟩
  · rw [show nr = 34 from BitVec.eq_of_toNat_eq h] at ran
    exact Gk.dispatch_when m (handler := fun _ => Pause.execute) rfl (fun r => Gk.block _ m r) ran
  · rw [show nr = 42 from BitVec.eq_of_toNat_eq h] at ran
    exact m.trans (.setter (SetterFrame.VsockCall.dispatch sockets ran))
  · rw [show nr = 61 from BitVec.eq_of_toNat_eq h] at ran
    exact Gk.dispatch_when m (handler := fun a => growingStacks (Wait4.execute a)) rfl
      (fun r => Gk.growing (Gk.waitCall _) m r) ran
  · rw [show nr = 117 from BitVec.eq_of_toNat_eq h] at ran
    obtain ⟨groups,tasks,_⟩ := CredentialFrame.dispatch (.inl rfl) ran
    have same : r.kernel.processes = k.processes := congrArg Prod.fst groups
    exact m.trans (.setter ⟨tasks, fun q => by simp only [KernelData.process?, same]⟩)
  · rw [show nr = 119 from BitVec.eq_of_toNat_eq h] at ran
    obtain ⟨groups,tasks,_⟩ := CredentialFrame.dispatch (.inr rfl) ran
    have same : r.kernel.processes = k.processes := congrArg Prod.fst groups
    exact m.trans (.setter ⟨tasks, fun q => by simp only [KernelData.process?, same]⟩)
  · rw [show nr = 218 from BitVec.eq_of_toNat_eq h] at ran
    exact Gk.returning m (fun a => SetTidAddress.execute a.arg1) rfl
      (fun r => Gk.setTidAddress _ m r) ran
  · rw [show nr = 230 from BitVec.eq_of_toNat_eq h] at ran
    exact m.trans (.setter (SetterFrame.SleepCall.dispatch ran))
  · rw [show nr = 293 from BitVec.eq_of_toNat_eq h] at ran
    exact m.trans (.setter (SetterFrame.PipeCreate.dispatch ran).1)
  · rw [show nr = 302 from BitVec.eq_of_toNat_eq h] at ran
    exact m.trans (.setter (SetterFrame.prlimit ran).1)
  · rw [show nr = 318 from BitVec.eq_of_toNat_eq h] at ran
    exact m.trans (.setter (SetterFrame.Random.dispatch ran).1)

theorem clock_g {L : ExitConditions} {tid : Tid} {base k : KernelData} {raw answers cpu r} (m : ConditionalStep L tid base k)
    (ran : Syscalls.execute k 228 raw answers cpu = .ok r) : ConditionalStep L tid base r.kernel := by
  have read (n) : Gk L tid base ((privconst% LinuxUser.Syscalls.Time.ClockGettime
      LinuxUser.Syscalls.Time.ClockGettime.readClock) n) := by
    run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
      `LinuxUser.Syscalls.Time.ClockGettime `LinuxUser.Syscalls.Time.ClockGettime.readClock))))
    repeat' first
      | with_reducible exact Files.WriteActions.KernelKeeps.current
      | with_reducible exact Files.WriteActions.KernelKeeps.process
      | with_reducible exact Files.WriteActions.KernelKeeps.task
      | gk_walk
  have time (clock : Clock) : Gk L tid base (Time.readTime clock) := fun m run =>
    m.trans (.setter ((privconst% ProvableZdr.Gate.Proof.ProcFrames ProvableZdr.Gate.Proof.SetterFrame.ClockRead.time) _ run))
  have bytes (a b f) : Gk L tid base (writeUserBytes a b f) := fun m run => Gk.memory m (Procs.MemoryFrame.write run)
  have reading (c : Clock) : Gk L tid base (Time.ClockGettime.Choice.read c) := by
    unfold Time.ClockGettime.Choice.read readLeadingError? peekError? peekAnswer?
    repeat' first
      | with_reducible apply time
      | with_reducible apply Files.WriteActions.KernelKeeps.discarded
      | with_reducible exact Files.WriteActions.KernelKeeps.answer
      | with_reducible exact Files.WriteActions.KernelKeeps.getState
      | gk_walk
  have body (a : Time.ClockGettime.Arguments) : Gk L tid base (Time.ClockGettime.execute a) := by
    unfold Time.ClockGettime.execute
    repeat' first
      | with_reducible apply read
      | with_reducible apply reading
      | with_reducible apply time
      | with_reducible apply bytes
      | with_reducible exact Gk.process _ _ (fun _ => rfl)
      | with_reducible exact Gk.currentTask _ (fun _ => rfl) (fun _ => rfl)
      | with_reducible exact Files.WriteActions.KernelKeeps.process
      | with_reducible exact Files.WriteActions.KernelKeeps.task
      | with_reducible exact Files.WriteActions.KernelKeeps.answer
      | with_reducible exact Files.WriteActions.KernelKeeps.getState
      | gk_walk
  exact Gk.returning m (fun a => growingStacks (Time.ClockGettime.execute (.decode a))) rfl
    (fun run => Gk.growing (body _) m run) ran

theorem socket_g {L : ExitConditions} {tid : Tid} {base k : KernelData} {raw answers cpu r} (m : ConditionalStep L tid base k)
    (ran : Syscalls.execute k 41 raw answers cpu = .ok r) : ConditionalStep L tid base r.kernel :=
  Gk.returning m (fun a => Socket.Create.execute (.decode a)) rfl
    (fun run => Installs.socket_preserves (ConditionalStep L tid base) (fun _ _ _ h => h.trans (.tables rfl rfl))
      (fun _ _ _ _ _ _ _ h => h.trans (.tables rfl rfl)) _ m run) ran

private theorem ioctl_body {L : ExitConditions} {tid : Tid} {base : KernelData} (args : LinuxUser.Syscalls.Ioctl.Arguments)
    {ctx last : Context} {out}
    (m : ConditionalStep L tid base ctx.kernel) (site : IoctlSite args.descriptor.toNat ctx.kernel)
    (ran : (LinuxUser.Syscalls.Ioctl.execute args).run ctx = .ok (out,last)) : ConditionalStep L tid base last.kernel := by
  have nsm (a b) : Gk L tid base (Nsm.ioctl a b) := fun m run => m.trans (.setter (SetterFrame.nsm_ioctl a b run))
  unfold LinuxUser.Syscalls.Ioctl.execute at ran
  have tail := run_get_bind ran
  dsimp only at tail
  obtain ⟨table, c1, tableRan, tail⟩ := run_bind_ok tail
  obtain ⟨rfl, found⟩ := run_getFileTable tableRan
  obtain ⟨d, c2, dRan, tail⟩ := run_bind_ok tail
  have kept := Reads.descriptor _ _ _ dRan
  have prior : ConditionalStep L tid base c2.kernel := kept ▸ m
  cases d with
  | none => cases tail; exact prior
  | some d =>
    have number := run_descriptorContext dRan
    have kind := site table d.entry d.openFile found (number ▸ d.descriptorPresent) d.openFilePresent
    dsimp only at tail
    -- lean-x86: the O_PATH check is inside the driver branch of `FileOperations.ioctl`.
    unfold LinuxUser.Syscalls.Files.FileOperations.ioctl at tail
    rcases kind with ⟨node,eq⟩ | ⟨pipe,eq⟩
    · simp only [eq] at tail
      unfold DriverFile.ioctl at tail
      suffices action : Gk L tid base _ from action prior tail
      repeat' first
        | with_reducible apply nsm
        | with_reducible apply Gk.mapped
        | gk_walk
    · simp only [eq] at tail
      suffices action : Gk L tid base _ from action prior tail
      repeat' gk_walk

theorem ioctl_g {L : ExitConditions} {tid : Tid} {base k : KernelData} {raw : RawArguments} {answers cpu r} (m : ConditionalStep L tid base k)
    (site : IoctlSite (raw.arg1.setWidth 32).toNat k)
    (ran : Syscalls.execute k 16 raw answers cpu = .ok r) : ConditionalStep L tid base r.kernel := by
  apply Gk.dispatch_when m (handler := fun a => growingStacks (LinuxUser.Syscalls.Ioctl.execute (.decode a)))
    rfl _ ran
  intro last out run
  exact Contracts.Sink.growing_stacks_preserves _
    (fun k => ConditionalStep L tid base k ∧ IoctlSite (raw.arg1.setWidth 32).toNat k)
    (ConditionalStep L tid base) (fun _ _ _ h => ioctl_body _ h.1 h.2)
    (fun _ a b c d e h => ⟨Gk.grow h.1 a b c d e, h.2.grow a b c d e⟩) ⟨m,site⟩ run

end ProvableZdr.Gate.Proof.KfSigkill
