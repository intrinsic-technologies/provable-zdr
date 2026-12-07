import ProvableZdr.Gate.Proof.Machine.PeerPagesResume
import ProvableZdr.Gate.Proof.Machine.ResumeTrace
import ProvableZdr.Gate.Proof.Machine.Defs

namespace ProvableZdr.Gate.Proof.KernelFrame
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs

/-- The retried operation, its file and task rows, and the resources that survive completion. -/
structure ResumeFrame (k u : KernelData) (tid : Tid) : Prop where
  pages : peerPages u
  ready : Files.DeliveryReady u
  noKvm : VM.NoKvm u
  sockets : OnlyVsockSockets u
  files : FilesKept k u
  passive : RetryRows tid k u
  trace : ∃ g m task entry wait, Quiet k g ∧ Quiet m u ∧ k.task? tid = some task ∧
    task.phase = .blocked entry wait ∧ Resume.Resumed k u tid task entry ∧
    Resume.RetryTrace g m tid task entry wait ∧ Resume.RetrySurroundings k g m u tid

theorem resume {s u tid answers es} (mi : MachineInv s)
    (step : Engine.step P s (.resume tid answers) = .next u es) :
    ResumeFrame s.external u.external tid := by
  obtain ⟨r, ran, rfl⟩ := Resume.resume_cases step
  obtain ⟨_, facts⟩ := mi.procs
  have ready := Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions
  obtain ⟨_, last, body, kernel⟩ := Resume.run_value ran
  have rows := Resume.resume_trace_full ready mi.sockets (facts.waits tid) ran
  have kept := (Resume.Fields.resume_files_ready (s := s) ⟨mi.childCalls.gate, mi.childFds.toChildFdTables, mi.childCalls.rseq, ready⟩
    mi.sockets (facts.waits tid) ran).2
  change ResumeFrame s.external r.kernel tid
  rw [kernel] at rows kept ⊢
  obtain ⟨pages, ready, free, sockets, passive⟩ := Fields.PeerPages.Retry.growing_rows
    mi.peerPages ready mi.pid1.noKvm mi.sockets (facts.waits tid) body
  exact ⟨pages, ready, free, sockets, kept, passive, rows⟩

/-- A blocked engine read keeps its open-file witness when PID 1 retries any wait. -/
theorem ResumeFrame.peerRead {s u : KernelState} (old : ChildFds.BlockedReadPipe s)
    (frame : ResumeFrame s.external u.external pid1) : ChildFds.BlockedReadPipe u := by
  obtain ⟨_, _, _, _, _, _, _, _, _, history, _, _⟩ := frame.trace
  intro id t e w child engine row blocked number
  obtain ⟨prior, ⟨b, was, phase⟩, ch⟩ := frame.passive.waits id e w child ⟨t, row, blocked⟩
  obtain ⟨prev, before, kept⟩ := history.others id t child row
  cases Option.some.inj (before.symm.trans was)
  have exe := childExecutable_of_task (s := s) (u := u) history.exe row before kept.1
  obtain ⟨file, pipe, slot⟩ := old child (exe.symm.trans engine) before phase number
  refine ⟨file, ?_, ?_⟩
  · cases ch with
    | same => exact pipe
    | reaped => rcases pipe with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
  · simpa only [descriptorId, row, before, Option.bind_eq_bind, Option.bind_some, kept.2.1,
      KernelData.fileTable?, frame.passive.tables] using slot

private theorem live_iff {t : Task} : t.exitWork = none ↔ ∀ w, t.phase ≠ .exiting w := by
  cases ph : t.phase <;> simp [Task.exitWork, ph]

/-- The actual retry keeps the same three entries and open-file IDs of a surviving engine. -/
theorem engine_descriptor_retry {s : KernelState} {tid answers r} (mi : MachineInv s)
    (ran : Syscalls.run s.external answers (Syscalls.resume tid) (Engine.cpuInfo P) = .ok r) :
    EngineDescriptorFrame s r.kernel (fun _ => False) := by
  obtain ⟨_, facts⟩ := mi.procs
  have ready := Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions
  obtain ⟨_, last, body, finish⟩ := Resume.run_value ran
  obtain ⟨_, _, actor, e, w, _, _, found, blocked, resumed, _, _⟩ :=
    Resume.resume_trace_full ready mi.sockets (facts.waits tid) ran
  obtain ⟨_, _, _, _, rows⟩ := Fields.PeerPages.Retry.growing_descriptors
    mi.peerPages ready mi.pid1.noKvm mi.sockets (facts.waits tid) body
  rw [← finish] at rows
  intro id task _ now live engine
  have origin : ∃ old, s.external.task? id = some old ∧ old.exitWork = none ∧
      task.space = old.space ∧ task.fileTable = old.fileTable := by
    by_cases same : id = tid
    · subst id
      have own := resumed.self task now
      exact ⟨actor, found, by simp [Task.exitWork, blocked], own.1, own.2.1⟩
    · obtain ⟨old, was, kept⟩ := resumed.others id task same now
      obtain ⟨other, hit, alive⟩ := rows.live id task same now (live_iff.mpr live)
      cases Option.some.inj (was.symm.trans hit)
      exact ⟨old, was, alive, kept.1, kept.2.1⟩
  obtain ⟨old, was, alive, space, table⟩ := origin
  have image := childExecutable_of_task (s := s) (u := {s with external := r.kernel})
    resumed.exe now was space
  refine .inl ⟨⟨old, was, live_iff.mp alive, image.symm.trans engine⟩, ?_⟩
  intro fd _ entry held
  obtain ⟨before, hit, slot⟩ := resolved_iff.mp held
  cases Option.some.inj (was.symm.trans hit)
  exact resolved_iff.mpr ⟨task, now, table ▸ rows.entries _ _ _ slot⟩

end ProvableZdr.Gate.Proof.KernelFrame
