import ProvableZdr.Gate.Proof.BootModel
import ProvableZdr.Gate.LinuxLemmas.LoadInit

namespace ProvableZdr.Gate.Proof.Cleanup
open Spec Spec.Gate LinuxUser LinuxUserPrelude

/-- The private queue, process-wide queue and wake flag are distinct in
LinuxUser. A blocked signal would stay queued even with the default action. -/
structure Pid1SignalsQuiet (k : KernelData) : Prop where
  task : ∀ t, k.task? pid1 = some t →
    t.pendingSignals = [] ∧ t.sharedSignalWake = false ∧ t.blockedSignals = 0
  group : ∀ p, k.process? pid1.toProcessId = some p → p.sharedPending = []

theorem Pid1SignalsQuiet.not_pending {k : KernelData} (q : Pid1SignalsQuiet k)
    {t : Task} (found : k.task? pid1 = some t) : t.signalPending = false := by
  obtain ⟨pending, wake, _⟩ := q.task t found
  simp [Task.signalPending, Task.unblockedSignals, wake, pending]

/-- The certified ordinary-instruction frame leaves the two kernel tables
alone, including when the instruction writes memory. -/
theorem Pid1SignalsQuiet.of_tables {k u : KernelData} (q : Pid1SignalsQuiet k)
    (tasks : u.tasks = k.tasks) (groups : u.processes = k.processes) : Pid1SignalsQuiet u := by
  constructor
  · simpa only [KernelData.task?, tasks] using q.task
  · simpa only [KernelData.process?, groups] using q.group

private theorem loader_quiet {p exe argv envp cfg boot choice s}
    (loaded : (Loader.loadInit p exe argv envp cfg boot choice).toOption = some s) :
    Pid1SignalsQuiet s.external := by
  obtain ⟨_, rfl⟩ := LinuxLemmas.loadInit_build loaded
  constructor
  · intro task found
    have concrete := Option.some.inj found
    subst task
    exact ⟨rfl,rfl,rfl⟩
  · intro proc found
    have concrete := Option.some.inj found
    subst proc
    rfl

/-- Every permitted installed boot has empty private and shared queues,
an empty signal mask, and no queued wakeup. -/
theorem boot_pid1_signals_quiet {b s} (loaded : sBoot installed gateElf b = some s) :
    Pid1SignalsQuiet s.external := by
  unfold sBoot at loaded
  cases image : readExecutable gateElf with
  | error err => simp [image, Except.toOption] at loaded
  | ok exe =>
    simp only [image, Except.toOption] at loaded
    exact loader_quiet (p := P) (exe := exe) (argv := b.arguments) (envp := b.environmentOptions)
      (choice := b.choice) loaded

end ProvableZdr.Gate.Proof.Cleanup
