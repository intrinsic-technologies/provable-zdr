import ProvableZdr.Gate.Proof.Machine.KernelFrame.Reply
import ProvableZdr.Gate.Proof.Machine.KernelFrame.DescriptorEntry
import ProvableZdr.Gate.Contracts.Launch.ForkReply

namespace ProvableZdr.Gate.Proof.KernelFrame
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs

/-- A successful fork returns the new TID and installs the parent's duplicated VM and copied
descriptor table. A refused fork returns an errno and leaves the kernel alone. -/
inductive ForkOutcome (k : KernelData) : Syscalls.Result → Prop where
  | refused {r} (same : r.kernel = k) (reason : ∃ e : Syscalls.Errno, r.outcome = .returns e.result) :
      ForkOutcome k r
  | made {r n task proc parent files child group}
      (found : k.task? pid1 = some task) (space : k.space? task.space = some parent)
      (sourceTable : k.fileTable? task.fileTable = some files)
      (built : Forks.Made k r.kernel task proc parent files n child group)
      (backing : r.kernel.backing = (parent.duplicate k.backing).2)
      (bounded : n < pidMaxLimit) (out : r.outcome = .returns (BitVec.ofNat 64 n)) : ForkOutcome k r

theorem fork_result_storage {s : KernelState} {tid answers r} (mi : MachineInv s)
    (call : KernelData.PendingSyscall s.external tid)
    (nr : Engine.syscallNumber call.entry.context = 57)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) :
    tid = pid1 ∧ ForkOutcome s.external r ∧ r.kernel.fileSystem = s.external.fileSystem := by
  have actor : tid = pid1 := by
    apply Classical.byContradiction
    intro off
    have number := mi.childCalls.pending_number off call
    rw [nr] at number
    exact absurd number (by decide)
  subst tid
  refine ⟨rfl, ?_⟩
  rw [nr] at ran
  obtain ⟨_, v, last, raw, eq, returned⟩ := ForkRows.result_raw mi call.selected ran
  obtain ⟨parent, entry, proc, space, table, fs, caller, ph, process, vm, files, context, _⟩ :=
    fork_success_lookups raw
  have found : s.external.task? pid1 = some parent := by
    simpa only [KernelData.currentTask?, call.selected, Option.bind_some] using caller
  have spaceAt : s.external.space? parent.space = some space := by
    simpa only [KernelData.currentSpace?, caller, Option.bind_some] using vm
  have sourceTable : s.external.fileTable? parent.fileTable = some table := by
    simpa only [KernelData.currentFileTable?, caller, Option.bind_some] using files
  rcases Forks.fork_run_storage call.selected caller ph process vm files context raw with
    ⟨same, err, value⟩ | ⟨n, child, group, made, value, hi, backing, fs⟩
  · exact ⟨.refused (eq.trans same) ⟨err, value ▸ returned⟩, congrArg KernelData.fileSystem (eq.trans same)⟩
  · exact ⟨.made found spaceAt sourceTable (eq ▸ made) (eq ▸ backing) hi (value ▸ returned), eq ▸ fs⟩

theorem fork_image_result {s : KernelState} {tid answers r} (mi : MachineInv s)
    (call : KernelData.PendingSyscall s.external tid)
    (nr : Engine.syscallNumber call.entry.context = 57)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) :
    tid = pid1 ∧ ForkOutcome s.external r := by
  obtain ⟨parent, result, _⟩ := fork_result_storage mi call nr ran
  exact ⟨parent, result⟩

theorem engine_descriptor_fork {s : KernelState} {tid answers r} (mi : MachineInv s)
    (call : KernelData.PendingSyscall s.external tid)
    (pending : s.external.pendingSyscall? tid = some call)
    (nr : Engine.syscallNumber call.entry.context = 57)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r)
    (exec : Tid → Prop) : EngineDescriptorFrame s r.kernel exec := by
  obtain ⟨rfl, result⟩ := fork_image_result mi call nr ran
  obtain ⟨_, facts⟩ := mi.procs
  have solo := facts.fork call pending nr
  intro id t child now _ engine
  have absent (hit : s.external.task? id = some t) : False := by
    rcases solo.task id (Std.TreeMap.mem_iff_isSome_getElem?.mpr (Option.isSome_of_eq_some hit)) with root | bad
    · exact child root
    · contradiction
  cases result with
  | refused same _ => exact (absent (same ▸ now)).elim
  | @made n parent proc space files born group found spaceAt _ made _ _ _ =>
    rw [made.task?_eq call.selected] at now
    split at now
    · subst id
      cases now
      have row : r.kernel.task? ⟨n⟩ = some t := made.task?_new
      have vm : r.kernel.space? t.space = some (space.duplicate s.external.backing).1 := by
        simp [KernelData.space?, made.spaces]
      have gate := mi.childCalls.gate.init parent found
      simp only [childExecutable, row, vm, found, spaceAt, Option.bind_some, Forks.duplicate_executable] at engine gate
      rw [gate] at engine
      contradiction
    · split at now
      · rename_i same
        exact (child same.symm).elim
      · exact (absent now).elim

end ProvableZdr.Gate.Proof.KernelFrame
