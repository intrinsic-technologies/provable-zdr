import ProvableZdr.Gate.Proof.Sub.KfFields.ParentRawIO
import ProvableZdr.Gate.Proof.Sub.KfFields.ParentRawExec
import ProvableZdr.Gate.Proof.Machine.ChildCensus

namespace ProvableZdr.Gate.Proof.Sub.KfFields.ParentRaw
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls KernelFrame

/-- In a raw child reply, every surviving PID-1 wait has its original saved entry.
Only reaping a named child can change the wait itself. -/
theorem child_reply {s : KernelState} {tid r answers} (mi : MachineInv s)
    (call : KernelData.PendingSyscall s.external tid) (child : tid ≠ pid1)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) :
    WaitBack s.external r.kernel := by
  have census : ∀ n ∈ childGateNumbers ++ Llama2c.allowedNumbers,
      n ∈ [2,3,8,9,10,11,12,16,33,34,117,119,158,218,302] ∨
      n ∈ [0,1,19,20] ∨ n = 59 ∨ n = 231 := by decide
  rcases census _ (mi.childCalls.pending_number child call) with ordinaryCall | transfer | exec | exit
  · exact .phase (ordinary mi call child ordinaryCall ran)
  · exact io mi call child transfer ran
  · exact .phase (execve mi call child (BitVec.eq_of_toNat_eq exec) ran)
  · exact exit_group mi call (BitVec.eq_of_toNat_eq exit) ran

/-- Completion can deliver signals or refresh a user context. Its surviving waits
already occur in the raw result of the child's handler. -/
theorem completed {s u : KernelState} {tid r answers es} (mi : MachineInv s)
    {call : KernelData.PendingSyscall s.external tid} (pending : s.external.pendingSyscall? tid = some call)
    (child : tid ≠ pid1)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r)
    (done_ : Engine.completeSyscall P s tid r = .next u es) : WaitBack s.external u.external := by
  have handled := (KernelFrame.handlerKept mi pending ran).1
  exact (child_reply mi call child ran).trans (.kept (ScheduleRows.complete handled.2.1 handled.2.2 done_).waits)

/-- Socket and pipe waits, including partially completed vectored transfers, retain
their full operands. The exception has the stale-PID wait4 form. -/
theorem WaitBack.exact_wait {k u : KernelData} (h : WaitBack k u) {e w}
    (ordinary : ∀ addr usage, w ≠ .child .stalePid addr usage)
    (found : Coverage.WaitingAt u pid1 e w) : Coverage.WaitingAt k pid1 e w := by
  obtain ⟨old,row,changed⟩ := h.waits found
  cases changed with
  | same => exact row
  | reaped => exact (ordinary _ _ rfl).elim

end ProvableZdr.Gate.Proof.Sub.KfFields.ParentRaw
