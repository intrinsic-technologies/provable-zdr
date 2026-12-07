import ProvableZdr.Gate.Proof.Machine.Fields.MasksReplySimple
import ProvableZdr.Gate.Proof.Machine.Fields.MasksReplyFile
import ProvableZdr.Gate.Proof.Machine.Pid1Install

namespace ProvableZdr.Gate.Proof.MaskSteps
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls LinuxUserProofs Walk Transfers

theorem Masked.process (pid : ProcessId) (f : Process → Process)
    (same : ∀ p, processSignalView (f p) = processSignalView p) :
    Masked (modifyKernel fun k => k.modifyProcess pid f) := by
  rintro c _ _ m ⟨⟩
  apply m.setter
  refine ⟨fun _ => rfl, fun q => ?_⟩
  rw [Procs.process?_modifyProcess]
  split
  · subst q; cases hit : c.kernel.process? pid <;> simp [same]
  · rfl

theorem clock_rows {k raw answers cpu r} (m : Rows k)
    (ran : Syscalls.execute k 228 raw answers cpu = .ok r) : Rows r.kernel := by
  have read (n) : Masked ((privconst% LinuxUser.Syscalls.Time.ClockGettime LinuxUser.Syscalls.Time.ClockGettime.readClock) n) := by
    run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
      `LinuxUser.Syscalls.Time.ClockGettime `LinuxUser.Syscalls.Time.ClockGettime.readClock))))
    repeat' first
      | with_reducible exact Files.WriteActions.KernelKeeps.current
      | with_reducible exact Files.WriteActions.KernelKeeps.process
      | with_reducible exact Files.WriteActions.KernelKeeps.task
      | mask_walk
  have time (clock : Clock) : Masked (Time.readTime clock) := fun m run =>
    m.setter ((privconst% ProvableZdr.Gate.Proof.ProcFrames ProvableZdr.Gate.Proof.SetterFrame.ClockRead.time) _ run)
  have bytes (a b f) : Masked (writeUserBytes a b f) := fun m run => m.memory (Procs.MemoryFrame.write run)
  -- lean-x86: the reading is `Choice.read`, an optional leading `EINVAL`, then `readTime`.
  have choice (cl : Clock) : Masked (Time.ClockGettime.Choice.read cl) := by
    have discardAnswer : Masked (discard readAnswer : SysM PUnit) := by
      rintro ⟨u,answers,events,failed,cpu⟩ _ _ prior ran
      cases answers <;> cases ran; exact prior
    unfold Time.ClockGettime.Choice.read readLeadingError?
    repeat' first
      | with_reducible apply time
      | with_reducible exact Files.WriteActions.KernelKeeps.peekError
      | exact discardAnswer
      | with_reducible exact Files.WriteActions.KernelKeeps.answer
      | with_reducible exact Files.WriteActions.KernelKeeps.getState
      | mask_walk
  have body (a : Time.ClockGettime.Arguments) : Masked (Time.ClockGettime.execute a) := by
    unfold Time.ClockGettime.execute
    repeat' first
      | with_reducible apply read
      | with_reducible apply choice
      | with_reducible apply time
      | with_reducible apply bytes
      | with_reducible exact Masked.process _ _ (fun _ => rfl)
      | with_reducible exact Masked.currentTask _ (fun _ => ⟨id,id,fun _ _ h _ => h⟩)
      | with_reducible exact Files.WriteActions.KernelKeeps.process
      | with_reducible exact Files.WriteActions.KernelKeeps.task
      | with_reducible exact Files.WriteActions.KernelKeeps.answer
      | with_reducible exact Files.WriteActions.KernelKeeps.getState
      | mask_walk
  exact Masked.returning m (fun a => growingStacks (Time.ClockGettime.execute (.decode a))) rfl
    (fun run => Masked.growing (body _) m run) ran

theorem socket_rows {k raw answers cpu r} (m : Rows k)
    (ran : Syscalls.execute k 41 raw answers cpu = .ok r) : Rows r.kernel :=
  Masked.returning m (fun a => Socket.Create.execute (.decode a)) rfl
    (fun run => Installs.socket_preserves Rows (fun _ _ _ h => h.tables rfl rfl)
      (fun _ _ _ _ _ _ _ h => h.tables rfl rfl) _ m run) ran

private theorem ioctl_body (args : LinuxUser.Syscalls.Ioctl.Arguments) {ctx last : Context} {out}
    (m : Rows ctx.kernel) (site : IoctlSite args.descriptor.toNat ctx.kernel)
    (ran : (LinuxUser.Syscalls.Ioctl.execute args).run ctx = .ok (out,last)) : Rows last.kernel := by
  have nsm (a b) : Masked (Nsm.ioctl a b) := fun m run => m.setter (SetterFrame.nsm_ioctl a b run)
  obtain ⟨_, _, same | ⟨c, before, body⟩⟩ := Transfers.ioctl_result args site ran
  · rw [same]; exact m
  · have held : Rows c.kernel := before ▸ m
    exact nsm _ _ held body

theorem ioctl_rows {k : KernelData} {raw : RawArguments} {answers cpu r} (m : Rows k)
    (site : IoctlSite (raw.arg1.setWidth 32).toNat k) (ran : Syscalls.execute k 16 raw answers cpu = .ok r) :
    Rows r.kernel := by
  apply Masked.dispatch m (handler := fun a => growingStacks (LinuxUser.Syscalls.Ioctl.execute (.decode a))) rfl _ ran
  intro last out run
  exact Contracts.Sink.growing_stacks_preserves _ (fun k => Rows k ∧ IoctlSite (raw.arg1.setWidth 32).toNat k)
    Rows (fun _ _ _ h => ioctl_body _ h.1 h.2) (fun _ a b c d e h => ⟨h.1.grow a b c d e, h.2.grow a b c d e⟩)
    ⟨m,site⟩ run

end ProvableZdr.Gate.Proof.MaskSteps
