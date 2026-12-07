import ProvableZdr.Gate.Proof.ProcessDomain
import ProvableZdr.Gate.Contracts.Coverage.BlockedWait

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUserProofs

/-- Waits used by the measured wrappers and the child. -/
def GateWait : Wait → Prop
  | .pipeRead .. | .pipeWrite .. | .pipeReadv .. | .pipeWritev .. => True
  | .child .. | .pause | .sleep _ => True
  | .socket (.vsock _) => True
  | _ => False

/-- Every blocked task holds a wait from the gate's syscall catalog. -/
def GateWaits (k : KernelData) : Prop :=
  ∀ tid task entry wait, k.task? tid = some task → task.phase = .blocked entry wait → GateWait wait

theorem GateWaits.of_tasks {k u : KernelData} (old : GateWaits k) (same : u.tasks = k.tasks) :
    GateWaits u :=
  fun tid t e w hit => old tid t e w (by simpa only [KernelData.task?, same] using hit)

theorem GateWaits.of_kept {k u : KernelData} (old : GateWaits k) (frame : Coverage.WaitsKept k u) :
    GateWaits u := by
  intro tid t e w hit blocked
  obtain ⟨before, was, phase⟩ := frame tid e w ⟨t, hit, blocked⟩
  exact old tid before e w was phase

theorem GateWaits.setTask {k : KernelData} (old : GateWaits k) (tid : Tid) (task : Task)
    (allowed : ∀ e w, task.phase = .blocked e w → GateWait w) : GateWaits (k.setTask tid task) := by
  intro other t e w hit phase
  rw [task?_setTask] at hit
  split at hit
  · cases hit
    exact allowed e w phase
  · exact old other t e w hit phase

theorem GateWaits.boot {b s} (loaded : sBoot installed gateElf b = some s) : GateWaits s.external := by
  intro tid t e w hit phase
  have mem := Std.TreeMap.mem_iff_isSome_getElem?.mpr (Option.isSome_of_eq_some hit)
  obtain rfl : tid = pid1 := by simpa using (ProcessDomain.boot loaded).task tid mem
  obtain ⟨init, found, user⟩ := (boot_pid1_process loaded).2
  cases Option.some.inj (found.symm.trans hit)
  rw [user] at phase
  contradiction

end ProvableZdr.Gate.Proof
