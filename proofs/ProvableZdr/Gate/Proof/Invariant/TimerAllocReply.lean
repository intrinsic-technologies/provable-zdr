import ProvableZdr.Gate.Proof.Machine.Pid1Install
import ProvableZdr.Gate.Proof.Machine.ScheduleRows
import ProvableZdr.Gate.Proof.Invariant.TimerChildFrames
import ProvableZdr.Gate.Proof.Invariant.TimerOpen

namespace ProvableZdr.Gate.Proof.Timerfd
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls

private abbrev EmptyFilters (k : KernelData) :=
  ∀ id t, k.task? id = some t → t.seccompFilters = []

/-- The machine fields needed across an allocating handler and its final signal delivery. -/
private structure Ready (k : KernelData) : Prop where
  timer : NoTimerfd k
  delivery : Files.DeliveryReady k
  filters : EmptyFilters k

private theorem Ready.handled {k u : KernelData} (h : Ready k) (walk : Handled k u) : Ready u := by
  refine ⟨h.timer.of_kept_files walk.replied.files, walk.ready h.delivery, ?_⟩
  intro id t found
  obtain ⟨prior, was, filters, _⟩ := walk.tasks id t found
  exact filters.trans (h.filters id prior was)

private theorem Ready.install {k : KernelData} (h : Ready k) (table fd file flag)
    (kind : ∀ timer, file.target ≠ .timerfd timer) : Ready (k.installOpenFile table fd file flag) :=
  ⟨h.timer.install table fd file flag kind, ⟨h.delivery.root, h.delivery.init, h.delivery.actions⟩, h.filters⟩

private theorem Ready.machine {s : KernelState} (mi : MachineInv s) : Ready s.external :=
  ⟨mi.timers, Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions, mi.seccomp⟩

private theorem returning {s u : KernelState} {tid es r nr args answers}
    (action : RawArguments → SysM (BitVec 64))
    (which : catalog.lookup nr = some (Handler.returning action))
    (body : ∀ {ctx last : Context} {v}, ctx.kernel = s.external → Ready ctx.kernel →
      (action args).run ctx = .ok (v,last) → Ready last.kernel)
    (source : Ready s.external) (ran : Syscalls.execute s.external nr args answers (Engine.cpuInfo P) = .ok r)
    (done_ : Engine.completeSyscall P s tid r = .next u es) : (NoTimerfd u.external ∧ Files.defaultActions u.external) ∧ Seccomp u := by
  obtain ⟨next, ordinary⟩ := Walk.dispatch_keeps (Φ := Ready)
    (post := fun out => ∀ context fp, out ≠ .restores context fp) which
    (fun _ _ walk h => Ready.handled h walk) (fun inner => by
      obtain ⟨v, raw, ordinary⟩ := Walk.returning_run inner
      exact ⟨body rfl source raw, by first | exact ordinary.1 | exact ordinary⟩) ran
  have completed := ScheduleRows.complete next.delivery ordinary done_
  exact ⟨⟨next.timer.of_kept_files (ChildKept.complete next.delivery ordinary done_).files,
    completed.actions next.delivery.actions⟩, completed.filters next.filters⟩

theorem reply_pipe_create_machine_fields {s u : KernelState} {tid es r raw answers}
    (mi : MachineInv s) (ran : Syscalls.execute s.external 293 raw answers (Engine.cpuInfo P) = .ok r)
    (done_ : Engine.completeSyscall P s tid r = .next u es) : (NoTimerfd u.external ∧ Files.defaultActions u.external) ∧ Seccomp u := by
  apply returning (fun a => growingStacks (Pipe.create a.arg1 (a.arg2.setWidth 32))) rfl _
    (Ready.machine mi) ran done_
  intro ctx last v _ source accepted
  apply Contracts.Sink.growing_stacks_preserves _ Ready Ready _ _ source accepted
  · intro first value final old ran
    rcases Installs.pipe_run_at _ _ (Quiet.refl first.kernel) ran with quiet |
      ⟨mid, caller, table, limit, slot, rd, wr, reader, writer, id, pipes,
        quiet, _, _, _, _, rtag, wtag, same⟩
    · exact Ready.handled old (.of_quiet quiet)
    · rw [same]
      have next := Ready.handled old (.of_quiet quiet)
      have a := Ready.install next caller.fileTable rd reader (raw.arg2.setWidth 32 &&& Syscalls.Files.OpenFlags.O_CLOEXEC != 0) (fun timer eq => by rw [rtag] at eq; contradiction)
      have b := Ready.install a caller.fileTable wr writer (raw.arg2.setWidth 32 &&& Syscalls.Files.OpenFlags.O_CLOEXEC != 0) (fun timer eq => by rw [wtag] at eq; contradiction)
      exact ⟨b.timer, ⟨b.delivery.root, b.delivery.init, b.delivery.actions⟩, b.filters⟩
  · intro k id start count permissions kind old
    exact Ready.handled old (.of_quiet (Quiet.grow k id start count permissions kind))

theorem reply_dup2_machine_fields {s u : KernelState} {tid es r raw answers}
    (mi : MachineInv s) (ran : Syscalls.execute s.external 33 raw answers (Engine.cpuInfo P) = .ok r)
    (done_ : Engine.completeSyscall P s tid r = .next u es) : (NoTimerfd u.external ∧ Files.defaultActions u.external) ∧ Seccomp u := by
  apply returning (fun a => Syscalls.Files.Dup2.execute (.decode a)) rfl _
    (Ready.machine mi) ran done_
  intro ctx last v source old accepted
  rcases Installs.dup2_run _ accepted with same | ⟨table, caller, descriptor, _, _, _, how⟩
  · rwa [same]
  let k := ctx.kernel.modifyFileTable caller.fileTable (·.insert
    (Syscalls.Files.Dup2.Arguments.decode raw).newDescriptor.toNat ⟨descriptor.entry.openFileId, false⟩)
  have middle : Ready k := ⟨old.timer, ⟨old.delivery.root, old.delivery.init, old.delivery.actions⟩, old.filters⟩
  rcases how with same | ⟨id, events, released⟩
  · rw [same]; exact middle
  · have socks : OnlyVsockSockets k := fun id sock found => mi.sockets id sock (source ▸ found)
    exact Ready.handled middle (.of_quiet (Quiet.releaseChecked socks released))


theorem reply_socket_create_machine_fields {s u : KernelState} {tid es r raw answers}
    (mi : MachineInv s) (ran : Syscalls.execute s.external 41 raw answers (Engine.cpuInfo P) = .ok r)
    (done_ : Engine.completeSyscall P s tid r = .next u es) : (NoTimerfd u.external ∧ Files.defaultActions u.external) ∧ Seccomp u := by
  apply returning (fun a => Socket.Create.execute (.decode a)) rfl _ (Ready.machine mi) ran done_
  intro ctx last v _ held accepted
  apply Installs.socket_preserves Ready _ _ _ held accepted
  · intro k table fd h
    exact ⟨h.timer, ⟨h.delivery.root, h.delivery.init, h.delivery.actions⟩, h.filters⟩
  · intro k table fd sockets id status flag h
    have mid : Ready ({k with sockets} : KernelData) :=
      ⟨h.timer, ⟨h.delivery.root, h.delivery.init, h.delivery.actions⟩, h.filters⟩
    exact mid.install _ _ _ _ (fun _ eq => nomatch eq)

theorem reply_open_any_machine_fields {s u : KernelState} {tid es r raw answers}
    (mi : MachineInv s) (ran : Syscalls.execute s.external 2 raw answers (Engine.cpuInfo P) = .ok r)
    (done_ : Engine.completeSyscall P s tid r = .next u es) : (NoTimerfd u.external ∧ Files.defaultActions u.external) ∧ Seccomp u := by
  let req := (Syscalls.Files.Open.Arguments.decode raw).toRequest
  apply returning (fun a => growingStacks (Syscalls.Files.Open.execute (.decode a))) rfl _
    (Ready.machine mi) ran done_
  intro ctx last v _ source accepted
  apply Contracts.Sink.growing_stacks_preserves req.execute Ready Ready _ _ source accepted
  · intro first value final old body
    obtain ⟨rs, choice, _, kernel, _⟩ := Files.open_run_effect body
    rw [kernel]
    refine ⟨open_effect_no_timerfd old.timer choice, open_effect_delivery old.delivery choice, ?_⟩
    exact fun id t found => old.filters id t (by
      simpa only [KernelData.task?, Files.open_effect_tasks choice] using found)
  · intro k id start count permissions kind old
    exact Ready.handled old (.of_quiet (Quiet.grow k id start count permissions kind))

theorem reply_pipe_create_fields {s u : KernelState} {tid es r raw answers}
    (mi : MachineInv s) (ran : Syscalls.execute s.external 293 raw answers (Engine.cpuInfo P) = .ok r)
    (done_ : Engine.completeSyscall P s tid r = .next u es) : NoTimerfd u.external ∧ Files.defaultActions u.external :=
  (reply_pipe_create_machine_fields mi ran done_).1

theorem reply_dup2_fields {s u : KernelState} {tid es r raw answers}
    (mi : MachineInv s) (ran : Syscalls.execute s.external 33 raw answers (Engine.cpuInfo P) = .ok r)
    (done_ : Engine.completeSyscall P s tid r = .next u es) : NoTimerfd u.external ∧ Files.defaultActions u.external :=
  (reply_dup2_machine_fields mi ran done_).1

theorem reply_socket_create_fields {s u : KernelState} {tid es r raw answers}
    (mi : MachineInv s) (ran : Syscalls.execute s.external 41 raw answers (Engine.cpuInfo P) = .ok r)
    (done_ : Engine.completeSyscall P s tid r = .next u es) : NoTimerfd u.external ∧ Files.defaultActions u.external :=
  (reply_socket_create_machine_fields mi ran done_).1

theorem reply_open_any_fields {s u : KernelState} {tid es r raw answers}
    (mi : MachineInv s) (ran : Syscalls.execute s.external 2 raw answers (Engine.cpuInfo P) = .ok r)
    (done_ : Engine.completeSyscall P s tid r = .next u es) : NoTimerfd u.external ∧ Files.defaultActions u.external :=
  (reply_open_any_machine_fields mi ran done_).1

theorem timers_reply_pipe_create {s u : KernelState} {tid es r raw answers}
    (mi : MachineInv s) (ran : Syscalls.execute s.external 293 raw answers (Engine.cpuInfo P) = .ok r)
    (done_ : Engine.completeSyscall P s tid r = .next u es) : NoTimerfd u.external :=
  (reply_pipe_create_fields mi ran done_).1

theorem timers_reply_dup2 {s u : KernelState} {tid es r raw answers}
    (mi : MachineInv s) (ran : Syscalls.execute s.external 33 raw answers (Engine.cpuInfo P) = .ok r)
    (done_ : Engine.completeSyscall P s tid r = .next u es) : NoTimerfd u.external :=
  (reply_dup2_fields mi ran done_).1

theorem timers_reply_socket_create {s u : KernelState} {tid es r raw answers}
    (mi : MachineInv s) (ran : Syscalls.execute s.external 41 raw answers (Engine.cpuInfo P) = .ok r)
    (done_ : Engine.completeSyscall P s tid r = .next u es) : NoTimerfd u.external :=
  (reply_socket_create_fields mi ran done_).1

theorem timers_reply_open_any {s u : KernelState} {tid es r raw answers}
    (mi : MachineInv s) (ran : Syscalls.execute s.external 2 raw answers (Engine.cpuInfo P) = .ok r)
    (done_ : Engine.completeSyscall P s tid r = .next u es) : NoTimerfd u.external :=
  (reply_open_any_fields mi ran done_).1

end ProvableZdr.Gate.Proof.Timerfd
