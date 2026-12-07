import ProvableZdr.Gate.Proof.Sub.KfSigkill.ReplyCurrentWalk

/-! # `ResumeKillStep` through the scalar handlers, `wait4`, the descriptor allocators and the devices

Copy of the parent's `PubSimple.lean` (itself a copy of `MaskSteps.simple_rows`, `clock_rows`,
`socket_rows`, `ioctl_rows`, `arch_rows`) with `ResumeKillStep tid base` in place of
`Frame.Publication.Rows base`. -/

namespace ProvableZdr.Gate.Proof.KfSigkill
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls LinuxUserProofs Walk Transfers

/-- Table and signal-view frames for the scalar handlers, wait4 and the descriptor allocators. -/
theorem simple_rk {tid : Tid} {base k : KernelData} {nr raw answers cpu r} (m : ResumeKillStep tid base k)
    (sockets : OnlyVsockSockets k)
    (member : nr.toNat ∈ [2,3,8,9,10,11,12,33,34,42,61,117,119,218,230,293,302,318])
    (ran : Syscalls.execute k nr raw answers cpu = .ok r) : ResumeKillStep tid base r.kernel := by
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
    exact Rk.dispatch m (handler := fun _ => Pause.execute) rfl (fun r => Rk.block _ m r) ran
  · rw [show nr = 42 from BitVec.eq_of_toNat_eq h] at ran
    exact m.trans (.setter (SetterFrame.VsockCall.dispatch sockets ran))
  · rw [show nr = 61 from BitVec.eq_of_toNat_eq h] at ran
    exact Rk.dispatch m (handler := fun a => growingStacks (Wait4.execute a)) rfl
      (fun r => Rk.growing (Rk.waitCall _) m r) ran
  · rw [show nr = 117 from BitVec.eq_of_toNat_eq h] at ran
    obtain ⟨groups,tasks,_⟩ := CredentialFrame.dispatch (.inl rfl) ran
    have same : r.kernel.processes = k.processes := congrArg Prod.fst groups
    exact m.trans (.setter ⟨tasks, fun q => by simp only [KernelData.process?, same]⟩)
  · rw [show nr = 119 from BitVec.eq_of_toNat_eq h] at ran
    obtain ⟨groups,tasks,_⟩ := CredentialFrame.dispatch (.inr rfl) ran
    have same : r.kernel.processes = k.processes := congrArg Prod.fst groups
    exact m.trans (.setter ⟨tasks, fun q => by simp only [KernelData.process?, same]⟩)
  · rw [show nr = 218 from BitVec.eq_of_toNat_eq h] at ran
    exact Rk.returning m (fun a => SetTidAddress.execute a.arg1) rfl
      (fun r => Rk.setTidAddress _ m r) ran
  · rw [show nr = 230 from BitVec.eq_of_toNat_eq h] at ran
    exact m.trans (.setter (SetterFrame.SleepCall.dispatch ran))
  · rw [show nr = 293 from BitVec.eq_of_toNat_eq h] at ran
    exact m.trans (.setter (SetterFrame.PipeCreate.dispatch ran).1)
  · rw [show nr = 302 from BitVec.eq_of_toNat_eq h] at ran
    exact m.trans (.setter (SetterFrame.prlimit ran).1)
  · rw [show nr = 318 from BitVec.eq_of_toNat_eq h] at ran
    exact m.trans (.setter (SetterFrame.Random.dispatch ran).1)

theorem clock_rk {tid : Tid} {base k : KernelData} {raw answers cpu r} (m : ResumeKillStep tid base k)
    (ran : Syscalls.execute k 228 raw answers cpu = .ok r) : ResumeKillStep tid base r.kernel := by
  have read (n) : Rk tid base ((privconst% LinuxUser.Syscalls.Time.ClockGettime
      LinuxUser.Syscalls.Time.ClockGettime.readClock) n) := by
    run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
      `LinuxUser.Syscalls.Time.ClockGettime `LinuxUser.Syscalls.Time.ClockGettime.readClock))))
    repeat' first
      | with_reducible exact Files.WriteActions.KernelKeeps.current
      | with_reducible exact Files.WriteActions.KernelKeeps.process
      | with_reducible exact Files.WriteActions.KernelKeeps.task
      | rk_walk
  have time (clock : Clock) : Rk tid base (Time.readTime clock) := fun m run =>
    m.trans (.setter ((privconst% ProvableZdr.Gate.Proof.ProcFrames ProvableZdr.Gate.Proof.SetterFrame.ClockRead.time) _ run))
  -- lean-x86: the reading is `Choice.read`, an optional leading `EINVAL`, then `readTime`.
  have choice (cl : Clock) : Rk tid base (Time.ClockGettime.Choice.read cl) := by
    have discardAnswer : Rk tid base (discard readAnswer : SysM PUnit) := by
      rintro ⟨u,answers,events,failed,cpu⟩ _ _ prior ran
      cases answers <;> cases ran; exact prior
    unfold Time.ClockGettime.Choice.read readLeadingError?
    repeat' first
      | with_reducible apply time
      | with_reducible exact Files.WriteActions.KernelKeeps.peekError
      | exact discardAnswer
      | with_reducible exact Files.WriteActions.KernelKeeps.answer
      | with_reducible exact Files.WriteActions.KernelKeeps.getState
      | rk_walk
  have bytes (a b f) : Rk tid base (writeUserBytes a b f) := fun m run => Rk.memory m (Procs.MemoryFrame.write run)
  have body (a : Time.ClockGettime.Arguments) : Rk tid base (Time.ClockGettime.execute a) := by
    unfold Time.ClockGettime.execute
    repeat' first
      | with_reducible apply read
      | with_reducible apply choice
      | with_reducible apply time
      | with_reducible apply bytes
      | with_reducible exact Rk.process _ _ (fun _ => rfl)
      | with_reducible exact Rk.currentTask _ (fun _ => rfl) (fun _ => rfl)
      | with_reducible exact Files.WriteActions.KernelKeeps.process
      | with_reducible exact Files.WriteActions.KernelKeeps.task
      | with_reducible exact Files.WriteActions.KernelKeeps.answer
      | with_reducible exact Files.WriteActions.KernelKeeps.getState
      | rk_walk
  exact Rk.returning m (fun a => growingStacks (Time.ClockGettime.execute (.decode a))) rfl
    (fun run => Rk.growing (body _) m run) ran

theorem socket_rk {tid : Tid} {base k : KernelData} {raw answers cpu r} (m : ResumeKillStep tid base k)
    (ran : Syscalls.execute k 41 raw answers cpu = .ok r) : ResumeKillStep tid base r.kernel :=
  Rk.returning m (fun a => Socket.Create.execute (.decode a)) rfl
    (fun run => Installs.socket_preserves (ResumeKillStep tid base) (fun _ _ _ h => h.trans (.tables rfl rfl))
      (fun _ _ _ _ _ _ _ h => h.trans (.tables rfl rfl)) _ m run) ran

private theorem ioctl_body {tid : Tid} {base : KernelData} (args : LinuxUser.Syscalls.Ioctl.Arguments)
    {ctx last : Context} {out}
    (m : ResumeKillStep tid base ctx.kernel) (site : IoctlSite args.descriptor.toNat ctx.kernel)
    (ran : (LinuxUser.Syscalls.Ioctl.execute args).run ctx = .ok (out,last)) : ResumeKillStep tid base last.kernel := by
  have nsm (a b) : Rk tid base (Nsm.ioctl a b) := fun m run => m.trans (.setter (SetterFrame.nsm_ioctl a b run))
  obtain ⟨_, _, same | ⟨c, before, body⟩⟩ := Transfers.ioctl_result args site ran
  · rw [same]; exact m
  · exact nsm _ _ (before ▸ m) body

theorem ioctl_rk {tid : Tid} {base k : KernelData} {raw : RawArguments} {answers cpu r} (m : ResumeKillStep tid base k)
    (site : IoctlSite (raw.arg1.setWidth 32).toNat k)
    (ran : Syscalls.execute k 16 raw answers cpu = .ok r) : ResumeKillStep tid base r.kernel := by
  apply Rk.dispatch m (handler := fun a => growingStacks (LinuxUser.Syscalls.Ioctl.execute (.decode a)))
    rfl _ ran
  intro last out run
  exact Contracts.Sink.growing_stacks_preserves _
    (fun k => ResumeKillStep tid base k ∧ IoctlSite (raw.arg1.setWidth 32).toNat k)
    (ResumeKillStep tid base) (fun _ _ _ h => ioctl_body _ h.1 h.2)
    (fun _ a b c d e h => ⟨Rk.grow h.1 a b c d e, h.2.grow a b c d e⟩) ⟨m,site⟩ run

/-- Setting the child's FS base changes only the caller's phase. -/
theorem arch_rk {tid : Tid} {base : KernelData} {s : KernelState} {t answers r} (mi : MachineInv s)
    (m : ResumeKillStep tid base s.external)
    (call : KernelData.PendingSyscall s.external t) (number : Engine.syscallNumber call.entry.context = 158)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) :
    ResumeKillStep tid base r.kernel := by
  obtain ⟨_, rfl | rfl⟩ := Procs.arch_result mi call number ran
  · exact m
  · obtain ⟨_,found,phase⟩ := pendingSyscall_lookup call
    exact m.trans (.set found _ rfl (by simp only [Task.exitWork, phase]))

end ProvableZdr.Gate.Proof.KfSigkill
