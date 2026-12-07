import ProvableZdr.Gate.Contracts.Coverage.PhaseKept

namespace ProvableZdr.Gate.Proof.Coverage
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86Proofs CallSetup

/-- An observed PID-1 call exposes the measured syscall row recorded in its
saved entry.  This is the local program-position theorem used by MachineInv. -/
theorem pid1CallSite_of_ctx {h : List Edge} {s u : KernelState} {d : Decision}
    {es : List Event} {c : Call} (reached : Reached installed h s)
    (ctx : Pid1Ctx s) (call : (Edge.mk s d u es).call = some c)
    (tid : c.tid = pid1) : Pid1CallSite (Edge.mk s d u es) c := by
  cases d with
  | run i => simp [Edge.call] at call
  | trigger file answers => simp [Edge.call] at call
  | network id event => simp [Edge.call] at call
  | externalPipeEnd _ => simp [Edge.call] at call
  | reapExternal pid => simp [Edge.call] at call
  | schedule target => simp [Edge.call] at call
  | reply answers =>
    cases curEq : s.external.current with
    | none => simp [Edge.call,curEq] at call
    | some current =>
      cases pending : s.external.pendingSyscall? current with
      | none => simp [Edge.call,curEq,pending] at call
      | some caller =>
        simp only [Edge.call,curEq,pending,bind,Option.bind,pure,Option.some.injEq] at call
        subst c
        change current = pid1 at tid
        subst current
        have found : s.external.task? pid1 = some caller.task := Option.get_mem caller.present
        have phase : caller.task.phase = .syscall caller.entry := by
          have valid := caller.pending
          change caller.task.phase.syscallEntry?.isSome = true at valid
          cases e : caller.task.phase <;>
            simp [e, Task.Phase.syscallEntry?, KernelData.PendingSyscall.entry] at valid ⊢
        have measured : MeasuredEntry caller.entry := ctx.pending found phase
        rcases measured with ⟨pc, ret, regs, rax, df⟩
        refine ⟨⟨pc, regs.site, ?_⟩, ?_⟩
        · exact regs
        · simpa [Pid1OpenFlagsCloexec] using regs.openFlags
  | resume target answers =>
    cases found : s.external.task? target with
    | none => simp [Edge.call,found] at call
    | some task =>
      cases phase : task.phase <;>
        simp only [Edge.call,found,phase,bind,Option.bind,pure,Option.some.injEq] at call <;>
        try contradiction
      case blocked entry wait =>
        subst c
        change target = pid1 at tid
        subst target
        have measured : MeasuredEntry entry := ctx.blocked found phase
        rcases measured with ⟨pc, ret, regs, rax, df⟩
        refine ⟨⟨pc, regs.site, ?_⟩, ?_⟩
        · exact regs
        · simpa [Pid1OpenFlagsCloexec] using regs.openFlags

end ProvableZdr.Gate.Proof.Coverage
