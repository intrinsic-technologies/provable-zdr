import ProvableZdr.Llama2c.Launch.Startup
import ProvableZdr.Llama2c.Launch.Basic
import ProvableZdr.Llama2c.Basic.Release
import ProvableZdr.Llama2c.Launch.HeapCarry
import ProvableZdr.Llama2c.Launch.Foreign.Segments
import ProvableZdr.Llama2c.Musl.Stdio.LaunchImage
import ProvableZdr.Mallocng.Launch

/-! # The launch's startup facts

C's startup lemmas take `Startup Llama2c.elfBytes`. The claim loads `Gate.engineElf`; both
embed `program/runq.elf`. The child's descriptor table holds only the two pipes
(`initialFds`), so no referenced description is a timerfd. -/

namespace ProvableZdr.Llama2c.Composition

open LinuxUser LinuxUserPrelude LinuxUserProofs.VM ProvableZdr.Spec ProvableZdr.Spec.Llama2c

/-- The engine ELF of the claim is the release ELF. -/
theorem engineElf_eq : Gate.engineElf = Llama2c.elfBytes := rfl

/-- The launch's startup facts. -/
theorem startupLaunch (l : Launch) : Launch.Startup Llama2c.elfBytes l.initial l.tid l.launch Llama2c.input := by
  refine ⟨engineElf_eq ▸ l.ok.loaded, rfl, rfl, l.ok.stack, ?_, ?_, ?_⟩
  · obtain ⟨uid, euid, gid, egid, secure, _⟩ := l.ok.ids
    exact ⟨uid.trans euid.symm, gid.trans egid.symm, secure⟩
  · intro fd f state deadline found timer
    rcases initialFds l fd f found with ⟨_, pipe⟩ | ⟨_, pipe⟩ <;> rw [pipe] at timer <;> contradiction
  · exact l.ok.child.2.1

/-- The initial heap's data base: the two writable file pages and the last BSS page
    (`Foreign.dataPagesAtLaunch`). -/
theorem firstHeap_dataBase_le (l : Launch) : (Concrete.firstHeap l).dataBase ≤ 3 :=
  Launch.Foreign.dataPagesAtLaunch (startupLaunch l).loaded

/-- The current process's `RLIMIT_DATA` soft limit is at least the frozen 5 GiB. -/
def DataLimitAt (k : KernelData) : Prop :=
  ∃ proc lim, k.currentProcess? = some proc ∧ proc.limits[RLIMIT_DATA]? = some lim ∧
    Llama2c.dataLimit ≤ lim.soft.toNat

/-- The launch installs `RLIMIT_DATA = 5 GiB` (`LaunchFor.resourceLimits`) and the loader keeps
    every inherited limit but the stack's. -/
theorem dataLimitAtLaunch (l : Launch) : DataLimitAt l.initial.external := by
  have lim := l.ok.resourceLimits
  obtain ⟨program, choice, _, _, hload⟩ := l.ok.loaded
  obtain ⟨interpreter, built⟩ := load_eq_build program Llama2c.input l.launch choice l.tid hload
  rw [built]
  obtain ⟨task, found, _, _, hproc, _⟩ := build_task program Llama2c.input l.launch choice l.tid interpreter
  let group : Process := { Process.afterExec l.launch.keptLimits l.launch.inherited.ignoredSignals with
    externalParent := l.launch.inherited.parentTgid.map .pid, childSubreaper := l.launch.inherited.childSubreaper
    unkillableCleared := l.launch.inherited.unkillableCleared && l.tid.toProcessId == ProcessId.namespaceInit }
  have current : (Loader.build Machine.Profile.platform program Llama2c.input l.launch choice l.tid interpreter).external.currentProcess?
      = some group := by
    simp only [KernelData.currentProcess?, KernelData.currentTask?, build_current, Option.bind_some, found, hproc]
    simp [Loader.build, Machine.ThreadContext.installUser, Machine.ThreadContext.install, Machine.initialState,
      KernelData.setTask, KernelData.process?, group]
  have data : group.limits[RLIMIT_DATA]? = some (fixedLimit Llama2c.dataLimit) := by
    change l.launch.keptLimits[RLIMIT_DATA]? = _
    simp only [Loader.Launch.keptLimits]
    split <;>
    · simp only [lim, Llama2c.limits, Std.TreeMap.getElem?_insert]
      simp [RLIMIT_DATA, RLIMIT_STACK, RLIMIT_AS, RLIMIT_NOFILE, RLIMIT_CORE]
  exact ⟨group, _, current, data, by decide⟩

/-- The read-only image tables mallocng reads, at launch (`Mallocng.rodataAtLaunch`). -/
theorem rodataAtLaunch (l : Launch) : Mallocng.RodataAtLaunch l.initial.external :=
  Mallocng.rodataAtLaunch (startupLaunch l).loaded

/-- The `fdopen` GOT word at launch, from the ELF's data image for those eight bytes. -/
theorem gotFdopenAtLaunch (l : Launch) : X86Proofs.memLoad l.initial.external 0x416fd8 64 = 0x40ef2c :=
  ((Musl.Stdio.LaunchImage.dataAtLaunch (startupLaunch l).loaded).load 0x416fd8 64 (by decide) (by decide)).trans
    (by decide +kernel)

end ProvableZdr.Llama2c.Composition
