import ProvableZdr.Gate.Proof.Machine.Fields.MasksRows
import ProvableZdr.Gate.Proof.Machine.ProcessDeparted

namespace ProvableZdr.Gate.Proof.MaskSteps
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls Walk Released

private structure Tables (k u : KernelData) : Prop where
  tasks : u.tasks = k.tasks
  groups : u.processes = k.processes
  sockets : OnlyVsockSockets u

private theorem Tables.next {k g u : KernelData} (h : Tables k g) (tasks : u.tasks = g.tasks)
    (procs : u.processes = g.processes) (net : u.sockets = g.sockets) : Tables k u :=
  ⟨tasks.trans h.tasks, procs.trans h.groups, fun id t hit => h.sockets id t (by simpa only [KernelData.socket?, net] using hit)⟩

private theorem releasePure {base} (g : KernelData) (file) (h : Tables base g) :
    Tables base (g.releaseOpenFile file) :=
  ⟨(Quiet.releaseOpenFile_quiet g file).tasks.trans h.tasks,
    (Quiet.releaseOpenFile_quiet g file).processes.trans h.groups,
    (Files.release_file_survivors g file).protocols h.sockets⟩

theorem releaseDeparted {k u : KernelData} {task es} (sockets : OnlyVsockSockets k)
    (ran : k.releaseDepartedE [task] = .ok (u, es)) : u.tasks = k.tasks ∧ u.processes = k.processes := by
  have after : Tables k u := KernelData.releaseDeparted_one_rec (Tables k) ⟨rfl,rfl,sockets⟩
    (fun _ _ _ _ h _ _ _ => h.next rfl rfl rfl) (fun g file h => releasePure g file h)
    (fun _ _ h => h.next rfl rfl rfl) (fun _ _ h => h.next rfl rfl rfl) (KernelData.releaseDepartedE_ok ran).1
  exact ⟨after.tasks, after.groups⟩

end ProvableZdr.Gate.Proof.MaskSteps
