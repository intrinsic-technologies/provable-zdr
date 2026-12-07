import ProvableZdr.Gate.Proof.BootModel
import LinuxUserProofs.VM.KvmRelease
import ProvableZdr.Gate.LinuxLemmas.LoadInit

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUserPrelude

/-- The live init thread and its thread group, including the two kernel
dispatch decisions for seccomp and namespace-init signal handling. -/
structure Pid1ProcessFacts (k : KernelData) : Prop where
  rootNamespace : k.hostFacts.nestedPidNamespace = .known false
  reaper : k.namespaceReaper = pid1
  task : ∃ t, k.task? pid1 = some t ∧ t.process = .namespaceInit ∧
    t.exitWork = none ∧ t.seccompFilters = []
  group : ∃ p, k.process? .namespaceInit = some p ∧ p.groupExit = none ∧
    p.leaderExitStatus = none ∧ p.unkillableCleared = false

theorem Pid1ProcessFacts.seccomp {k} (facts : Pid1ProcessFacts k)
    (call : KernelData.PendingSyscall k pid1) : Engine.seccompVerdict k call = .allow := by
  obtain ⟨t, found, _, _, filters⟩ := facts.task
  have eq : call.task = t := by
    change (k.task? pid1).get _ = t
    simp [found]
  simp [Engine.seccompVerdict, eq, filters]

theorem Pid1ProcessFacts.unkillable {k} (facts : Pid1ProcessFacts k) :
    k.unkillable .namespaceInit = true := by
  obtain ⟨p, found, alive, _, keepsInit⟩ := facts.group
  simp [KernelData.unkillable, found, alive, keepsInit]

theorem Pid1ProcessFacts.of_tables {k u : KernelData} (facts : Pid1ProcessFacts k)
    (root : u.hostFacts.nestedPidNamespace = k.hostFacts.nestedPidNamespace)
    (reaper : u.namespaceReaper = k.namespaceReaper)
    (tasks : u.tasks = k.tasks) (groups : u.processes = k.processes) : Pid1ProcessFacts u :=
  ⟨root.trans facts.rootNamespace, reaper.trans facts.reaper, by simpa only [KernelData.task?, tasks] using facts.task,
    by simpa only [KernelData.process?, groups] using facts.group⟩

private theorem loader_process {p exe argv envp cfg boot choice s}
    (loaded : (Loader.loadInit p exe argv envp cfg boot choice).toOption = some s) :
    Pid1ProcessFacts s.external ∧ ∃ t, s.external.task? pid1 = some t ∧ t.phase = .user := by
  obtain ⟨_, rfl⟩ := LinuxLemmas.loadInit_build loaded
  exact ⟨⟨rfl, rfl, ⟨_, rfl, rfl, rfl, rfl⟩, ⟨_, rfl, rfl, rfl, rfl⟩⟩, _, rfl, rfl⟩

theorem boot_pid1_process {b s} (loaded : sBoot installed gateElf b = some s) :
    Pid1ProcessFacts s.external ∧ ∃ t, s.external.task? pid1 = some t ∧ t.phase = .user := by
  unfold sBoot at loaded
  cases image : readExecutable gateElf with
  | error err => simp [image, Except.toOption] at loaded
  | ok exe =>
    simp only [image, Except.toOption] at loaded
    exact loader_process (p := P) (exe := exe) (argv := b.arguments) (envp := b.environmentOptions)
      (choice := b.choice) loaded

private theorem loader_noKvm {p exe argv envp cfg boot choice s}
    (loaded : (Loader.loadInit p exe argv envp cfg boot choice).toOption = some s)
    (isFresh : LinuxLemmas.Fresh boot) :
    LinuxUserProofs.VM.NoKvm s.external := by
  obtain ⟨_, rfl⟩ := LinuxLemmas.loadInit_build_fresh isFresh loaded
  exact ⟨by intro id f found; contradiction, rfl⟩

theorem boot_noKvm {b s} (loaded : sBoot installed gateElf b = some s) :
    LinuxUserProofs.VM.NoKvm s.external := by
  unfold sBoot at loaded
  cases image : readExecutable gateElf with
  | error err => simp [image, Except.toOption] at loaded
  | ok exe =>
    simp only [image, Except.toOption] at loaded
    exact loader_noKvm (p := P) (exe := exe) (argv := b.arguments) (envp := b.environmentOptions)
      (choice := b.choice) loaded ⟨rfl, rfl, rfl⟩

end ProvableZdr.Gate.Proof
