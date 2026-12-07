import ProvableZdr.Gate.Contracts.CallSetup.PendingPC
import ProvableZdr.Gate.Contracts.CallSetup.ParentVisibility
import ProvableZdr.Gate.Contracts.CallSetup.UserReturnContext
import ProvableZdr.Gate.LinuxLemmas.Syscall

namespace ProvableZdr.Gate.Proof.CallSetup
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Machine

/-- A returning completion retains the saved user PC even when rseq refresh
writes to the registered area on the way back to user mode. -/
theorem returning_syscall_pc {s z es} {r : Syscalls.Result} {v : BitVec 64}
    {caller : KernelData.PendingSyscall r.kernel pid1} (pending : r.kernel.pendingSyscall? pid1 = some caller)
    (outcome : r.outcome = .returns v) (quiet : caller.task.signalPending = false)
    (done : Engine.completeSyscall P s pid1 r = .next z es) :
    Control.selected z ∧ z.RIP = caller.entry.returnPoint.rip := by
  let ret := Engine.resumeSyscall {s with external := r.kernel} caller (Engine.returnFromSyscall caller.entry v)
  have found : ret.external.task? pid1 = some {caller.task with phase := .user} := by
    simp [ret,Engine.resumeSyscall,task?_setTask]
  have delivered : Engine.deliverSignals P ret pid1 r.events = .next z es := by
    simp only [Engine.completeSyscall,outcome,Rseq.guardTransition] at done
    split at done
    · split at done
      · exact absurd done ProvableZdr.Gate.LinuxLemmas.gap_ite_ne_next
      · simpa only [pending] using done
    · contradiction
  have refresh : Rseq.onUserReturn pid1 (.next ret r.events) = .next z es := by
    have signal : ({caller.task with phase := .user} : Task).signalPending = false := quiet
    simp only [Engine.deliverSignals,found,signal,Bool.false_eq_true,ite_false] at delivered
    exact delivered
  obtain ⟨current,phases,regs⟩ := user_return_context refresh
  have user : (z.external.task? pid1).map Task.phase = some .user := by rw [phases,found]; rfl
  obtain ⟨task,lookup,phase⟩ := Option.map_eq_some_iff.mp user
  exact ⟨⟨current.trans caller.selected,by simp [lookup,phase,Task.Phase.isUser]⟩,
    (congrArg (·.RIP) regs).trans rfl⟩

end ProvableZdr.Gate.Proof.CallSetup
