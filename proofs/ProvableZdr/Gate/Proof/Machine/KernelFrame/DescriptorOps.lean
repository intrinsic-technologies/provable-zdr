import ProvableZdr.Gate.Proof.Machine.KernelFrame.DescriptorEntry
import ProvableZdr.Gate.Proof.Machine.ProcessHandlers
import ProvableZdr.Gate.Proof.Machine.KernelFrame.DispatchReturn

namespace ProvableZdr.Gate.Proof.KernelFrame
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls

/-- Ordinary syscall operations can change open-file payloads, stage task exits, or restart a
wait. Every previously resolved slot survives and each live target task has a live source row. -/
structure DescriptorOps (k u : KernelData) : Prop where
  entries : EntriesKept k u
  alive : ∀ id t, u.task? id = some t → t.exitWork = none →
    ∃ old, k.task? id = some old ∧ old.exitWork = none
  free : VM.NoKvm u
  tables : u.fileTables = k.fileTables

namespace DescriptorOps

theorem same {k u : KernelData} (free : VM.NoKvm k)
    (tasks : u.tasks = k.tasks := by rfl) (tables : u.fileTables = k.fileTables := by rfl)
    (opened : u.openFiles = k.openFiles := by rfl) (vms : u.drivers.kvm = k.drivers.kvm := by rfl) : DescriptorOps k u :=
  ⟨.same tables opened, fun _ t hit active => ⟨t, by simpa only [KernelData.task?, tasks] using hit, active⟩,
    ⟨fun id file hit => free.files id file (opened ▸ hit), by change u.drivers.kvm.vms.toList = []; rw [vms]; exact free.vms⟩, tables⟩

theorem refl {k : KernelData} (free : VM.NoKvm k) : DescriptorOps k k := same free

theorem trans {k m u} (a : DescriptorOps k m) (b : DescriptorOps m u) : DescriptorOps k u := by
  refine ⟨a.entries.trans b.entries, ?_, b.free, b.tables.trans a.tables⟩
  intro id t hit active
  obtain ⟨prev, was, live⟩ := b.alive id t hit active
  exact a.alive id prev was live

theorem memory {k m u} (h : DescriptorOps k m) (frame : Procs.MemoryFrame m u) : DescriptorOps k u := by
  cases frame
  exact h.trans (.same h.free)

theorem grow {k m} (h : DescriptorOps k m) (id a n p kind) : DescriptorOps k (StackGrowth.grow m id a n p kind) := by
  unfold StackGrowth.grow
  split <;> exact h.trans (.same h.free)

theorem setTask {k m : KernelData} {id old} (h : DescriptorOps k m) (t : Task)
    (found : m.task? id = some old) (alive : t.exitWork = none → old.exitWork = none) :
    DescriptorOps k (m.setTask id t) := by
  apply h.trans
  refine ⟨.same, ?_, ⟨h.free.files, h.free.vms⟩, rfl⟩
  intro j b hit active
  rw [task?_setTask] at hit
  split at hit
  · subst j; cases hit; exact ⟨old, found, alive active⟩
  · exact ⟨b, hit, active⟩

theorem changingTask {k} (f : Task → Task) (phase : ∀ t, (f t).phase = t.phase) :
    Files.WriteActions.KernelKeeps (DescriptorOps k) (modifyCurrentTask f) := by
  intro c last v old ran
  obtain ⟨tid, t, _, found, kernel⟩ := run_modifyCurrentTask ran
  rw [kernel]
  exact old.setTask _ found (by simp only [Task.exitWork, phase, imp_self])

theorem growing {k} {α} {op : SysM α} (keep : Files.WriteActions.KernelKeeps (DescriptorOps k) op) :
    Files.WriteActions.KernelKeeps (DescriptorOps k) (growingStacks op) :=
  fun old ran => Installs.retry_fields (P := DescriptorOps k) (Q := DescriptorOps k) (fun _ _ _ _ _ _ h => grow h ..) keep old ran

theorem dispatch {k : KernelData} {nr raw answers cpu result handler}
    (catalogAt : catalog.lookup nr = some handler)
    (body : ∀ {last out}, (handler raw).run {kernel := k, answers, cpu} = .ok (out, last) →
      DescriptorOps k last.kernel)
    (ran : Syscalls.execute k nr raw answers cpu = .ok result) : DescriptorOps k result.kernel :=
  Walk.dispatch_noKvm (fun frame => frame.free) catalogAt body ran

theorem returning {k : KernelData} {nr raw answers cpu result} {f : RawArguments → SysM (BitVec 64)}
    (free : VM.NoKvm k) (which : catalog.lookup nr = some (Handler.returning f))
    (body : Files.WriteActions.KernelKeeps (DescriptorOps k) (f raw))
    (ran : Syscalls.execute k nr raw answers cpu = .ok result) : DescriptorOps k result.kernel :=
  Walk.returning_noKvm (refl free) (fun frame => frame.free) which body ran

theorem engine {s : KernelState} {k} (foot : DescriptorOps s.external k)
    (handled : ChildReplied s.external k) (exec : Tid → Prop) : EngineDescriptorFrame s k exec := by
  have active {t : Task} : t.exitWork = none ↔ ∀ w, t.phase ≠ .exiting w := by
    cases ph : t.phase <;> simp [Task.exitWork, ph]
  intro id t _ hit live image
  obtain ⟨old, was, space, table, _⟩ := handled.tasks id t hit
  obtain ⟨prev, earlier, ok⟩ := foot.alive id t hit (active.mpr live)
  cases Option.some.inj (was.symm.trans earlier)
  have cls := childExecutable_of_task (s := s) (u := {s with external := k}) handled.exe hit was space
  refine .inl ⟨⟨old, was, active.mp ok, cls.symm.trans image⟩, ?_⟩
  intro fd _ e src
  obtain ⟨prior, row, slot⟩ := resolved_iff.mp src
  cases Option.some.inj (was.symm.trans row)
  exact resolved_iff.mpr ⟨t, hit, table ▸ foot.entries _ _ _ slot⟩

end DescriptorOps
end ProvableZdr.Gate.Proof.KernelFrame
