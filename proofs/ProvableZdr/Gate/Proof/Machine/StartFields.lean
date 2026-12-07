import ProvableZdr.Gate.Proof.Machine.KernelFrame.Start
import ProvableZdr.Gate.Proof.Machine.ScheduleRows
import ProvableZdr.Gate.Proof.Machine.ChildHandlers
import ProvableZdr.Gate.Contracts.Sink.ResumeEdge

namespace ProvableZdr.Gate.Proof.StartFields
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls ScheduleRows

/-- The optional child-TID store and all stack retries preserve task and process rows. -/
theorem tables {k : KernelData} {address answers cpu r}
    (run : Syscalls.run k answers (Clone.start address) cpu = .ok r) :
    r.kernel.tasks = k.tasks ∧ r.kernel.processes = k.processes := by
  have project {v : KernelData} (frame : Procs.MemoryFrame k v) :
      v.tasks = k.tasks ∧ v.processes = k.processes := by cases frame; exact ⟨rfl, rfl⟩
  exact project (KernelFrame.start run).memory

/-- The optional child-TID store and all stack retries keep the descriptor tables and the
open-file descriptions. -/
theorem files {k : KernelData} {address answers cpu r}
    (run : Syscalls.run k answers (Clone.start address) cpu = .ok r) :
    r.kernel.fileTables = k.fileTables ∧ r.kernel.openFiles = k.openFiles := by
  have project {v : KernelData} (frame : Procs.MemoryFrame k v) :
      v.fileTables = k.fileTables ∧ v.openFiles = k.openFiles := by cases frame; exact ⟨rfl, rfl⟩
  exact project (KernelFrame.start run).memory

private theorem starting {k : KernelData} {id task ctx addr} (found : k.task? id = some task)
    (phase : task.phase = .starting ctx addr) :
    Kept k (k.modifyTask id fun t => {t with phase := .user}) := by
  refine ⟨rfl, ?_, fun _ => rfl, ?_, .modifyTask _ _ _ (fun _ _ _ held => by cases held), rfl, rfl⟩
  · intro q
    rw [task?_modifyTask]
    split
    · subst q
      rw [found]
      rfl
    · rfl
  · refine ⟨?_, fun _ p row => ⟨p,row,.refl p⟩⟩
    intro q t got
    rw [task?_modifyTask] at got
    split at got
    · subst q
      rw [found] at got
      cases got
      exact ⟨task,found,fun _ => ⟨by simp [Task.exitWork,phase],fun _ member => member⟩⟩
    · exact ⟨t,got,.refl t⟩

/-- The child-start branch preserves dispositions, filter chains and pending
SIGKILL facts through its TID store, switch to user mode and signal delivery. -/
theorem completed {s u : KernelState} {tid task ctx address answers r es}
    (mi : MachineInv s) (found : s.external.task? tid = some task)
    (phase : task.phase = .starting ctx address)
    (run : Syscalls.run s.external answers (Clone.start address) (Engine.cpuInfo P) = .ok r)
    (done_ : Engine.deliverSignals P {ctx.installUser s with
      external := r.kernel.modifyTask tid fun t => {t with phase := .user}} tid r.events = .next u es) :
    Kept s.external u.external := by
  obtain ⟨tasks, groups⟩ := tables run
  obtain ⟨fileTables, openFiles⟩ := files run
  have old := Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions
  have handled := Walk.run_action (Walk.cloneStart address) run
  have ready := handled.ready old
  have same : Kept s.external r.kernel :=
    ⟨ready.root.trans old.root.symm, fun q => by simp only [KernelData.task?, tasks],
      fun q => by simp only [KernelData.process?, groups], .same tasks groups, .same tasks, fileTables, openFiles⟩
  have next := starting (k := r.kernel) (id := tid)
    (by simpa only [KernelData.task?, tasks] using found) phase
  have live := (handled.started tid).2 old
  exact (same.trans next).trans (delivery live done_)

end ProvableZdr.Gate.Proof.StartFields
