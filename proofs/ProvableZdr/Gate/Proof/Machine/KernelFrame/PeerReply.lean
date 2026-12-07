import ProvableZdr.Gate.Proof.Machine.KernelFrame.ExitBytes
import ProvableZdr.Gate.Proof.Machine.KernelFrame.HandlerBytes
import ProvableZdr.Gate.Proof.Machine.KernelFrame.HandlerIoctl
import ProvableZdr.Gate.Proof.Machine.KernelFrame.HandlerMappings
import ProvableZdr.Gate.Proof.Machine.KernelFrame.PeerLimit
import ProvableZdr.Gate.Proof.Machine.KernelFrame.PeerOpen
import ProvableZdr.Gate.Proof.Machine.KernelFrame.PeerRetry

namespace ProvableZdr.Gate.Proof.KernelFrame
open Spec Spec.Gate LinuxUser LinuxUserProofs

/-- Exit cleanup includes userspace TID and robust-list stores, with any CoW repairs,
stack-growth retries and futex wake checks made by the actual operation. -/
theorem exit_cleanup_readable {h s w u answers r tid task work es a b} (inv : Invariant installed h s w)
    (mi : MachineInv s) (pk : PrefixData s.external) (current : s.external.current = some tid)
    (found : s.external.task? tid = some task) (phase : task.phase = .exiting work) (stage : work.stage = .cleanup)
    (ran : Syscalls.runOutcome s.external answers (Syscalls.advanceExit work) (Engine.cpuInfo P) = .ok r)
    (finished : Engine.completeSyscall P s tid r = .next u es)
    (read : Control.gateByte s a = some b) (readonly : ReadOnlyIsolatedAt s.external a) :
    Control.gateByte u a = some b := by
  have peer : tid ≠ pid1 := by
    rintro rfl
    obtain ⟨old, row, _, alive, _⟩ := mi.pid1.pid1Process.task
    cases Option.some.inj (row.symm.trans found)
    simp [Task.exitWork, phase] at alive
  obtain ⟨_, procs⟩ := mi.procs
  have other : task.process ≠ .namespaceInit :=
    fun eq => peer (congrArg ProcessId.leaderTid ((procs.leaders _ _ found).symm.trans eq))
  obtain ⟨avoid, _, _, evidence⟩ := PrefixExitExec.advanceExit_reads (P := fun _ => True) pk current found peer other ran
  obtain ⟨out, kept⟩ := evidence stage
  have eq := completed_exit out finished
  have frame : ParentReads s.external u.external := eq ▸ kept
  have task := (avoid.bssAll (fun _ => trivial) pk mi.peerPages.2).pid1Space
  exact frame.readable inv mi pk.bssValid (eq ▸ task) read readonly

/-- Each selected native child handler carries this source byte into its result. -/
def HandlerReadOn (numbers : List Nat) (s : KernelState) (answers : List Syscalls.Answer) (a : Nat) (b : UInt8) : Prop :=
  ∀ {tid r} (call : KernelData.PendingSyscall s.external tid), tid ≠ pid1 →
    s.external.pendingSyscall? tid = some call →
    (Engine.syscallNumber call.entry.context).toNat ∈ numbers →
    Syscalls.execute s.external (Engine.syscallNumber call.entry.context) (Engine.syscallArguments call.entry.context)
      answers (Engine.cpuInfo P) = .ok r → Control.gateByte {s with external := r.kernel} a = some b

/-- Child handlers left after the six administrative calls. -/
def HandlerRead := HandlerReadOn [0,1,2,3,9,10,11,12,16,19,20,33,59,231,302]

theorem HandlerRead.of_remaining {h s w answers a b} (inv : Invariant installed h s w) (mi : MachineInv s)
    (read : Control.gateByte s a = some b)
    (rest : HandlerReadOn [0,1,2,9,19,20,59,231,302] s answers a b) : HandlerRead s answers a b := by
  intro tid r call child found member ran
  by_cases fd : (Engine.syscallNumber call.entry.context).toNat ∈ [3,33]
  · exact (descriptor_handler_gateByte mi call fd ran a).trans read
  by_cases vm : (Engine.syscallNumber call.entry.context).toNat ∈ [10,11,12]
  · exact (peer_mapping_gateByte inv mi call child vm ran a).trans read
  by_cases ioctl : (Engine.syscallNumber call.entry.context).toNat = 16
  · rw [peer_ioctl_kernel mi call child (BitVec.eq_of_toNat_eq ioctl) ran]
    exact read
  exact rest call child found ((show ∀ n ∈ [0,1,2,3,9,10,11,12,16,19,20,33,59,231,302],
    n ∉ [3,33] → n ∉ [10,11,12] → n ≠ 16 → n ∈ [0,1,2,9,19,20,59,231,302] by decide) _ member fd vm ioctl) ran

/-- Read-only open and prlimit64 preserve the isolated source byte through retries.
The remaining raw handlers are I/O, mmap, execve and exit_group. -/
theorem HandlerReadOn.of_io_mmap_exec_exit {h s w answers a b} (inv : Invariant installed h s w)
    (mi : MachineInv s) (pk : PrefixData s.external) (read : Control.gateByte s a = some b)
    (readonly : ReadOnlyIsolatedAt s.external a) (rest : HandlerReadOn [0,1,9,19,20,59,231] s answers a b) :
    HandlerReadOn [0,1,2,9,19,20,59,231,302] s answers a b := by
  intro tid r call child found member ran
  by_cases opening : (Engine.syscallNumber call.entry.context).toNat = 2
  · exact peer_open_readable inv mi pk call child (BitVec.eq_of_toNat_eq opening) ran read readonly
  by_cases limit : (Engine.syscallNumber call.entry.context).toNat = 302
  · exact peer_prlimit_readable inv mi pk call child (BitVec.eq_of_toNat_eq limit) ran read readonly
  exact rest call child found ((show ∀ n ∈ [0,1,2,9,19,20,59,231,302], n ≠ 2 → n ≠ 302 →
    n ∈ [0,1,9,19,20,59,231] by decide) _ member opening limit) ran

/-- The selected task is at the exit stage that may store to userspace. -/
def CleanupSelected (k : KernelData) : Prop :=
  ∃ tid task work, k.current = some tid ∧ k.task? tid = some task ∧ task.phase = .exiting work ∧ work.stage = .cleanup

/-- After the admin-only child calls and exit stages, the pending native handler is
the only remaining source of writes for a visible parent's saved word. -/
theorem peer_reply_readable {h s w u answers es ctx a b} (inv : Invariant installed h s w) (mi : MachineInv s)
    (pk : PrefixData s.external) (step : Engine.step P s (.reply answers) = .next u es)
    (shown : Control.scrubContext s = some ctx) (read : Control.gateByte s a = some b)
    (readonly : CleanupSelected s.external → ReadOnlyIsolatedAt s.external a)
    (handler : HandlerRead s answers a b) :
    Control.gateByte u a = some b := by
  cases reply mi step with
  | @syscall tid call r pending ran finished =>
    have peer : tid ≠ pid1 := by
      rintro rfl
      obtain ⟨_, found, phase⟩ := pendingSyscall_lookup call
      simp [Control.scrubContext, found, phase] at shown
    rw [handler_completion_gateByte mi call pending ran finished a]
    by_cases pureCall : (Engine.syscallNumber call.entry.context).toNat ∈ [8,34,117,119,158,218]
    · exact (task_handler_gateByte mi call pureCall ran a).trans read
    · apply handler call peer pending _ ran
      exact (show ∀ n ∈ childGateNumbers ++ Llama2c.allowedNumbers, n ∉ [8,34,117,119,158,218] →
        n ∈ [0,1,2,3,9,10,11,12,16,19,20,33,59,231,302] by decide) _ (mi.childCalls.pending_number peer call) pureCall
  | @exit tid task work r current found phase ran finished =>
    by_cases cleanup : work.stage = .cleanup
    · exact exit_cleanup_readable inv mi pk current found phase cleanup ran finished read (readonly ⟨tid, task, work, current, found, phase, cleanup⟩)
    · exact (exit_final_gateByte inv mi pk current found phase cleanup ran finished a).trans read
  | start _ found phase => exact (pk.noStarting _ _ _ _ found phase).elim

end ProvableZdr.Gate.Proof.KernelFrame
