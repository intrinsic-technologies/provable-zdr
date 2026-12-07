import ProvableZdr.Gate.Contracts.Launch.ForkCall
import ProvableZdr.Gate.Proof.Invariant
import LinuxUserProofs.VM.Reply
import ProvableZdr.Gate.LinuxLemmas.Syscall

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs

/-- A reached PID-1 reply accepted by the engine executes the handler with the
saved syscall number and arguments, then completes that exact handler result. -/
theorem launch_reply_dispatch {h s w u es answers} (inv : Invariant installed h s w)
    {call : KernelData.PendingSyscall s.external pid1} (pending : s.external.pendingSyscall? pid1 = some call)
    (ran : Engine.step P s (.reply answers) = .next u es) :
    ∃ r, Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r ∧
      Engine.completeSyscall P s pid1 r = .next u es := by
  have allow := inv.endpoint.pid1Process.seccomp call
  simp only [Engine.step, call.selected, Option.isNone_some, Bool.false_and, Bool.false_eq_true,
    ite_false, pending, Engine.replySyscall, allow] at ran
  split at ran
  · rename_i stop _
    cases stop <;> contradiction
  · rename_i r dispatch
    exact ⟨r, dispatch, ran⟩

/-- Inversion at an accepted PID-1 fork reply. The handler, its signed return,
and the completion that produced the actual successor concern the same edge. -/
theorem fork_reply_dispatch {h s w u es answers} (inv : Invariant installed h s w)
    {call : KernelData.PendingSyscall s.external pid1} (pending : s.external.pendingSyscall? pid1 = some call)
    (nr : Engine.syscallNumber call.entry.context = 57)
    (ran : Engine.step P s (.reply answers) = .next u es) :
    ∃ r v, Syscalls.execute s.external 57 (Engine.syscallArguments call.entry.context) answers
      (Engine.cpuInfo P) = .ok r ∧ r.outcome = .returns v ∧
      (v.toInt < 0 ∨ (1 < v.toInt ∧ v.toInt < pidMaxLimit)) ∧
      Engine.completeSyscall P s pid1 r = .next u es := by
  obtain ⟨r, dispatch, done⟩ := launch_reply_dispatch inv pending ran
  rw [nr] at dispatch
  obtain ⟨v, ret, bounds⟩ := fork_syscall_result dispatch
  exact ⟨r,v,dispatch,ret,bounds,done⟩

/-- When the fork result has a quiet return-to-user, both the frozen call's
entry arguments and its signed result come from the accepted engine edge. -/
theorem fork_reply_observed_value {h s w u es answers} (inv : Invariant installed h s w)
    {call : KernelData.PendingSyscall s.external pid1} (pending : s.external.pendingSyscall? pid1 = some call)
    (nr : Engine.syscallNumber call.entry.context = 57)
    (quiet : ∀ r, Syscalls.execute s.external 57 (Engine.syscallArguments call.entry.context) answers
      (Engine.cpuInfo P) = .ok r → ∀ t, r.kernel.task? pid1 = some t →
        t.signalPending = false ∧ t.rseqNotify = false)
    (ran : Engine.step P s (.reply answers) = .next u es) :
    ∃ r v, Syscalls.execute s.external 57 (Engine.syscallArguments call.entry.context) answers
      (Engine.cpuInfo P) = .ok r ∧ r.outcome = .returns v ∧
      (Edge.mk s (.reply answers) u es).call = some ⟨pid1,57,Engine.syscallArguments call.entry.context,some v.toInt⟩ := by
  obtain ⟨r,v,dispatch,out,_,done⟩ := fork_reply_dispatch inv pending nr ran
  refine ⟨r,v,dispatch,out,?_⟩
  simp only [Engine.completeSyscall, out, Rseq.guardTransition] at done
  split at done
  · split at done
    · exact absurd done LinuxLemmas.gap_ite_ne_next
    · cases saved : r.kernel.pendingSyscall? pid1 with
      | none => simp [saved] at done
      | some parent =>
        simp only [saved] at done
        let ret := Engine.resumeSyscall { s with external := r.kernel } parent (Engine.returnFromSyscall parent.entry v)
        have task : ret.external.task? pid1 = some {parent.task with phase := .user} := by
          simp [ret, Engine.resumeSyscall, task?_setTask]
        obtain ⟨signals, rseq⟩ := quiet r dispatch parent.task (Option.get_mem parent.present)
        change Engine.deliverSignals P ret pid1 r.events = .next u es at done
        rw [VM.deliverSignals_quiet (by simp [task]; exact signals) (by simp [task,rseq]) _ none] at done
        have after := (Step.Result.next.inj done).1
        rw [← after]
        simp only [Edge.call, call.selected, pending, task, nr, Option.bind_eq_bind, Option.bind_some,
          Option.pure_def, Option.map_some]
        have value : (Machine.ThreadContext.capture ret).get .rax = v := by
          change (parent.entry.context.set .rax v).get .rax = v
          simp [Machine.ThreadContext.get, Machine.ThreadContext.set]
        rw [value]
        rfl
  · contradiction

end ProvableZdr.Gate.Proof
