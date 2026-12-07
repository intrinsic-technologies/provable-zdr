import ProvableZdr.Gate.Proof.Machine.ProcessResume
import ProvableZdr.Gate.Proof.Machine.ResumeTrace

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls

/-- Neither of these waits owns an open description. Their successful retries return
a value, possibly a restart code. -/
def SleepOrPause (w : Wait) : Prop := w = .pause ∨ ∃ timer, w = .sleep timer

private theorem sleepOrPause_body {tid t e w body out} {ctx last : Context}
    (kind : SleepOrPause w) (chosen : Resume.ChosenBody tid t e w body) (ran : body.run ctx = .ok (out, last)) :
    ∃ value, out = .returns value ∧ Procs.MemoryFrame ctx.kernel last.kernel := by
  rcases kind with rfl | ⟨timer, rfl⟩
  · cases chosen with
    | interrupt eq => cases eq
    | retry eq => cases eq
    | signal eq => cases eq; cases ran; exact ⟨_, rfl, .refl _⟩
  · exact (privconst% ProvableZdr.Gate.Proof.Machine.ProcessResume ProvableZdr.Gate.Proof.Procs.sleep_body) chosen ran

private structure SleepRetryRows (k u : KernelData) (tid : Tid) : Prop where
  opened : u.openFiles = k.openFiles
  tables : u.fileTables = k.fileTables
  kvm : u.drivers.kvm = k.drivers.kvm
  peers : ∀ other, other ≠ tid → u.task? other = k.task? other
  ended : ∀ new, u.task? tid = some new →
    (∃ context, new.phase = .parked context) ∨ ∃ entry code, new.phase = .interrupted entry code

private theorem sleepOrPause_rows {k u : KernelData} {tid t entry w}
    (kind : SleepOrPause w) (trace : Resume.RetryTrace k u tid t entry w) : SleepRetryRows k u tid := by
  obtain @⟨body, ctx, mid, out, committed, es, chosen, start, ran, recorded, released⟩ := trace
  obtain ⟨v, rfl, frame⟩ := sleepOrPause_body kind chosen ran
  have unchanged {a b : KernelData} (mem : Procs.MemoryFrame a b) :
      b.tasks = a.tasks ∧ b.openFiles = a.openFiles ∧ b.fileTables = a.fileTables ∧ b.drivers.kvm = a.drivers.kvm ∧
        b.current = a.current := by cases mem; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨sameTasks, files, tables, kvm, sel⟩ := unchanged frame
  rw [start] at sameTasks files tables kvm sel
  cases recorded with
  | returns caller cur value current row =>
    cases Option.some.inj ((show mid.kernel.current = some tid from sel).symm.trans current)
    have eq : u = {mid.kernel.setTask tid (Resume.returnedTask cur entry w v) with current := k.current} := by
      rcases kind with rfl | ⟨_, rfl⟩ <;> exact (congrArg Prod.fst (Except.ok.inj released)).symm
    rw [eq]
    refine ⟨files, tables, kvm, ?_, ?_⟩
    · intro other ne
      change ((_: KernelData).setTask tid _).task? other = _
      rw [task?_setTask, ite_eq_right (Ne.symm ne)]
      exact (congrArg (fun ts => ts.get? other) sameTasks).trans (by
        change (Resume.started k tid t entry).task? other = _
        rw [Resume.started, task?_setTask, ite_eq_right (Ne.symm ne)])
    · intro new found
      change ((_: KernelData).setTask tid _).task? tid = some new at found
      rw [task?_setTask, ite_eq_left rfl] at found
      cases found
      dsimp only [Resume.returnedTask]
      split <;> first | exact .inl ⟨_, rfl⟩ | exact .inr ⟨_, _, rfl⟩

/-- Once PID 1 returns from a sleep or pause retry, it has no pending or blocked
descriptor use. Other tasks keep both their saved wait and descriptor table. -/
theorem pid1_sleep_or_pause {s u : KernelState} {es answers task entry wait}
    (mi : MachineInv s) (found : s.external.task? pid1 = some task) (phase : task.phase = .blocked entry wait)
    (kind : SleepOrPause wait) (step : Engine.step P s (.resume pid1 answers) = .next u es) :
    (Pid1OutstandingWrite u ∧ (∀ n, Pid1NsmIoctl u n) ∧ ForkPipeStatuses u) ∧ ChildFds.BlockedReadPipe u := by
  obtain ⟨result, ran, rfl⟩ := Resume.resume_cases step
  obtain ⟨_, facts⟩ := mi.procs
  obtain ⟨g, m, original, saved, reason, pre, post, lookup, was, history, trace, around⟩ :=
    Resume.resume_trace_full (Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions)
      mi.sockets (fun t e w => facts.waits pid1 t e w) ran
  cases Option.some.inj (found.symm.trans lookup)
  cases phase.symm.trans was
  have kept := sleepOrPause_rows kind trace
  have off (sel : result.kernel.current = some pid1) : False := around.away (history.current _ sel)
  have ended {new} (row : result.kernel.task? pid1 = some new) := kept.ended new
    (by simpa only [KernelData.task?, post.tasks] using row)
  constructor
  · refine ⟨⟨?_, ?_⟩, fun n => ⟨?_, ?_⟩, fun selected => (off selected.1).elim⟩
    · rintro e n ⟨b, row, pending, _⟩
      rcases ended row with ⟨_, parked⟩ | ⟨_, _, interrupted⟩ <;> simp_all only [reduceCtorEq]
    · rintro e ⟨b, why, file, row, blocked, _⟩
      rcases ended row with ⟨_, parked⟩ | ⟨_, _, interrupted⟩ <;> simp_all only [reduceCtorEq]
    · intro pending _ _
      exact (off (pendingSyscall_lookup pending).1).elim
    · intro new e iter row waiting
      rcases ended row with ⟨_, ret⟩ | ⟨_, _, ret⟩ <;> rcases waiting with h | h <;> cases ret.symm.trans h
  · intro id b e w child engine row blocked number
    have peer : result.kernel.task? id = s.external.task? id := by
      simpa only [KernelData.task?, post.tasks, pre.tasks] using kept.peers id child
    have before := peer.symm.trans row
    have exe := childExecutable_of_task (s := s) (u := {s with external := result.kernel})
      history.exe row before rfl
    obtain ⟨file, pipe, slot⟩ := mi.childFds.readWaits child (exe.symm.trans engine) before blocked number
    refine ⟨file, pipe, ?_⟩
    have tables := post.tables.trans (kept.tables.trans pre.tables)
    simpa only [descriptorId, row, before, Option.bind_eq_bind, Option.bind_some, KernelData.fileTable?, tables] using slot

end ProvableZdr.Gate.Proof
