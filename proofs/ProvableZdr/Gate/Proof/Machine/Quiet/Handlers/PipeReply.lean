import ProvableZdr.Gate.Proof.Machine.Quiet.Handlers.PipeControl
import ProvableZdr.Gate.Proof.Machine.Quiet.TtyReply
import ProvableZdr.Gate.Proof.Machine.Quiet.TtyEngineReply
import ProvableZdr.Gate.LinuxLemmas.Syscall

/-! # Reply edges and the pipe bytes

A copy of `TtyReply` and `TtyEngineReply` for `PipeKept`. A reply edge keeps
every pipe's bytes except through the raw handler of the current task's pending call: its kernel
after the handler is kept by the completion (`complete_pipes`). -/

namespace ProvableZdr.Gate.Proof.Quiet.Handlers
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs

/-- Every return path following the syscall body keeps the pipe bytes, including sigreturn. -/
theorem complete_pipes {p : Machine.Platform} {s u : KernelState} {tid r es}
    (step : Engine.completeSyscall p s tid r = .next u es) : PipeKept r.kernel u.external := by
  unfold Engine.completeSyscall Rseq.guardTransition at step
  dsimp +zetaHave only at step
  split at step <;> try cases step
  cases out : r.outcome with
  | returns val =>
    simp only [out] at step
    -- lean-x86: a returned restart code ends at one of two gaps.
    split at step
    · exact absurd step ProvableZdr.Gate.LinuxLemmas.gap_ite_ne_next
    cases caller : r.kernel.pendingSyscall? tid with
    | none => simp [caller] at step
    | some c =>
      simp only [caller] at step
      exact deliver_pipes step
  | executes entry sp =>
    simp only [out] at step
    split at step <;> try cases step
    split at step <;> try cases step
    exact deliver_pipes step
  | restores context addr =>
    simp only [out] at step
    cases caller : r.kernel.pendingSyscall? tid with
    | none => simp [caller] at step
    | some c =>
      simp only [caller] at step
      split at step <;> try cases step
      rename_i restored saved
      have same := (congrArg (fun x : KernelData => x.pipes) (restoreFp_external saved)).trans rfl
      exact (PipeKept.same same).trans (deliver_pipes step)
  | blocked =>
    simp only [out] at step
    split at step
    · cases step; exact PipeKept.refl _
    · split at step <;> try cases step
      split at step <;> cases step
      exact PipeKept.refl _
  | exits =>
    simp only [out] at step
    split at step <;> cases step
    exact PipeKept.refl _

private theorem killed_pipes {s u : KernelState} {pid status es forced out}
    (ran : (privconst% LinuxUser.Engine LinuxUser.Engine.killProcessStep) s pid status es forced = .next u out) :
    PipeKept s.external u.external := by
  have h := fatalPipes s.external s pid status es forced (PipeKept.refl _)
  rw [ran] at h
  exact h

/-- Fault-style delivery for a seccomp trap handles a user disposition and nested signals. -/
private theorem seccomp_entry_pipes {p : Machine.Platform} (s : KernelState)
    (tid : Tid) (act : Signal.Action) (info : Signal.Info) {u : KernelState} {out}
    (ran : (match Engine.enterHandler p s tid Signal.SIGSYS act info [] with
      | .next entered events => Engine.deliverSignals p entered tid events
      | r => r) = .next u out) : PipeKept s.external u.external := by
  cases entered : Engine.enterHandler p s tid Signal.SIGSYS act info [] with
  | next v es =>
    rw [entered] at ran
    exact (enterHandler_pipes entered).trans (deliver_pipes ran)
  | _ => rw [entered] at ran; contradiction

/-- A raw syscall reply keeps the pipe bytes, or its handler ran on the source kernel and the
completion kept the bytes of the handler's kernel. -/
theorem replySyscall_pipes {p : Machine.Platform} {s u : KernelState} {tid answers es}
    (call : KernelData.PendingSyscall s.external tid)
    (ran : Engine.replySyscall p s call answers = .next u es) :
    PipeKept s.external u.external ∨
      ∃ r, Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
        (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo p) = .ok r ∧
        PipeKept r.kernel u.external := by
  unfold Engine.replySyscall at ran
  dsimp +zetaHave only at ran
  cases verdict : Engine.seccompVerdict s.external call <;> simp only [verdict] at ran
  case allow =>
    split at ran
    · rename_i stop _
      cases stop <;> contradiction
    · rename_i result executed
      exact .inr ⟨result, executed, complete_pipes ran⟩
  case returns =>
    split at ran <;> try cases ran
    split at ran <;> try cases ran
    have d := deliver_pipes ran
    exact .inl ((PipeKept.same rfl).trans d)
  case trap =>
    split at ran <;> try cases ran
    split at ran <;> try cases ran
    split at ran
    · exact .inl (killed_pipes ran)
    · let rax := call.entry.context.get .rax
      cases restart : Syscalls.Errno.restartCode? rax <;>
        simp only [rax] at restart <;> simp only [restart] at ran <;>
        (have d := seccomp_entry_pipes _ _ _ _ ran
         first
          | exact .inl ((PipeKept.same rfl).trans d)
          | (refine .inl ((PipeKept.same ?_).trans d)
             unfold Engine.settleInterrupted
             repeat first | rfl | split))
  case killProcess =>
    split at ran <;> try cases ran
    exact .inl (killed_pipes ran)
  case killThread =>
    split at ran <;> cases ran
    exact .inl (PipeKept.same (PipeExit.resources_pipes
      (ExitEffects.beginThread s.external tid call.task (.killed Signal.SIGSYS false) true)))

private theorem advance_pipes {s u : KernelState} {tid answers es} {body : Syscalls.SysM Syscalls.Outcome}
    (effect : PipeExit.Keeps s.external body)
    (step : (match Syscalls.runOutcome s.external answers body (Engine.cpuInfo P) with
      | .ok r => Engine.completeSyscall P s tid r
      | .error stop => Step.Result.ofStop .unsupportedForm stop) = .next u es) :
    PipeKept s.external u.external := by
  cases h : Syscalls.runOutcome s.external answers body (Engine.cpuInfo P) with
  | error stop => rw [h] at step; cases stop <;> contradiction
  | ok r =>
    rw [h] at step
    obtain ⟨last, ran, same⟩ := Walk.runOutcome_ok h
    have start := effect (ctx := {kernel := s.external, answers, cpu := Engine.cpuInfo P}) (PipeKept.refl _) ran
    have e : r.kernel.pipes = last.kernel.pipes := (congrArg (fun x : KernelData => x.pipes) same).trans rfl
    exact (start.trans (PipeKept.same e)).trans (complete_pipes step)

/-- A reply edge keeps the pipe bytes, or it runs the raw handler of the current task's pending
call on the source kernel, and the completion keeps the bytes of the handler's kernel. -/
theorem reply_pipes {s u : KernelState} {answers es}
    (step : Engine.step P s (.reply answers) = .next u es) :
    PipeKept s.external u.external ∨
      ∃ tid call r, s.external.current = some tid ∧ s.external.pendingSyscall? tid = some call ∧
        Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
          (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r ∧
        PipeKept r.kernel u.external := by
  unfold Engine.step at step
  dsimp +zetaHave only at step
  by_cases notify : (s.external.current.isNone && s.external.notifyingChild.isSome) = true
  · simp only [notify, ite_true] at step
    cases np : s.external.notifyParent answers with
    | none => rw [np] at step; contradiction
    | some pair =>
      obtain ⟨v, events⟩ := pair
      rw [np] at step; cases step
      exact .inl (PipeKept.same (PipeExit.resources_pipes (ExitNotify.parent np)))
  · simp only [notify, Bool.false_eq_true, ite_false] at step
    cases hc : s.external.current with
    | none => simp [hc] at step
    | some tid =>
      simp only [hc] at step
      cases pending : s.external.pendingSyscall? tid with
      | some call =>
        simp only [pending] at step
        rcases replySyscall_pipes call step with kept | ⟨r, ran, kept⟩
        · exact .inl kept
        · exact .inr ⟨tid, call, r, rfl, pending, ran, kept⟩
      | none =>
        simp only [pending] at step
        cases phase : (s.external.task? tid).map Task.phase with
        | none => simp [phase] at step
        | some ph =>
          simp only [phase] at step
          cases ph with
          | exec => exact .inl (advance_pipes (PipeExit.finishExec _) step)
          | exiting work => exact .inl (advance_pipes (PipeExit.advanceExit _ work) step)
          | starting context addr =>
            dsimp only at step
            cases run : Syscalls.run s.external answers (Syscalls.Clone.start addr) (Engine.cpuInfo P) with
            | error stop => rw [run] at step; cases stop <;> contradiction
            | ok r =>
              simp only [run, Rseq.guardTransition] at step
              split at step
              · have body := memory_pipes (KernelFrame.start run).memory
                exact .inl ((PipeKept.same body).trans (deliver_pipes step))
              · contradiction
          | _ => contradiction

end ProvableZdr.Gate.Proof.Quiet.Handlers
