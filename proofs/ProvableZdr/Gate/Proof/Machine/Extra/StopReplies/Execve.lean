import ProvableZdr.Gate.Proof.Machine.Extra.StopReplies.ExecDispatch
import ProvableZdr.Gate.Proof.Machine.Extra.StopReplies.ExecDelivery

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.StopReplies.Exec
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls

/-- An exec reply can return to its saved entry, stage a loader failure, or
install a new user image. Each completion keeps the original syscall history. -/
theorem step {h s u tid answers es r} (stop : KernelStop h s) (mi : MachineInv s) (noStart : NoStarting s.external)
    (call : KernelData.PendingSyscall s.external tid) (off : tid ≠ pid1) (nr : Engine.syscallNumber call.entry.context = 59)
    (ran : Syscalls.execute s.external 59 (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r)
    (done_ : Engine.completeSyscall P s tid r = .next u es) : KernelStop (h ++ [⟨s,.reply answers,u,es⟩]) u := by
  obtain ⟨_,facts⟩ := mi.procs
  obtain ⟨shape,held⟩ := dispatch stop noStart mi facts call off ran
  have inactive := (KernelFrame.childExecveFilesFilters mi call nr (nr ▸ ran)).1.1.rseq
  generalize eq : r.outcome = out at shape
  cases shape with
  | returns value state => exact returned held mi state.ready inactive eq done_
  | executes ip sp state => exact executed held mi state.ready inactive eq done_
  | exits _ =>
    obtain ⟨kernel,_,idle⟩ := completeSyscall_exits eq done_
    apply change_idle held.stop _ idle
    change u.external = {r.kernel with current := none}
    rw [← kernel,← idle]

end ProvableZdr.Gate.Proof.Extra.KernelStop.StopReplies.Exec
