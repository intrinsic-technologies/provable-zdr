import ProvableZdr.Gate.Proof.Machine.Quiet.TtyExit
import ProvableZdr.Gate.Proof.Machine.Quiet.TtyReply

namespace ProvableZdr.Gate.Proof.Quiet
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs

private theorem advance_ttys {s u : KernelState} {tid answers es} {body : Syscalls.SysM Syscalls.Outcome}
    (effect : TtyExit.Keeps s.external body)
    (step : (match Syscalls.runOutcome s.external answers body (Engine.cpuInfo P) with
      | .ok r => Engine.completeSyscall P s tid r
      | .error stop => Step.Result.ofStop .unsupportedForm stop) = .next u es) :
    TtyKept s.external u.external := by
  cases h : Syscalls.runOutcome s.external answers body (Engine.cpuInfo P) with
  | error stop => rw [h] at step; cases stop <;> contradiction
  | ok r =>
    rw [h] at step
    obtain ⟨last, ran, same⟩ := Walk.runOutcome_ok h
    have start := effect (ctx := {kernel := s.external, answers, cpu := Engine.cpuInfo P}) rfl ran
    exact .of_ttys ((complete_ttys TtyExit.fatalTtys step).trans ((congrArg KernelData.ttys same).trans start))

/-- Parent notifications, clone startup and process teardown share the reply decision with raw
syscalls. The raw syscall is in the reply census. -/
theorem reply_tty (all : CatalogHandlerFrames) {s u : KernelState} {answers es}
    (step : Engine.step P s (.reply answers) = .next u es)
    (safe : NoTtyWrite ⟨s,.reply answers,u,es⟩) (census : CensusCall ⟨s,.reply answers,u,es⟩) :
    TtyKept s.external u.external := by
  unfold Engine.step at step
  dsimp +zetaHave only at step
  by_cases notify : (s.external.current.isNone && s.external.notifyingChild.isSome) = true
  · simp only [notify, ite_true] at step
    cases np : s.external.notifyParent answers with
    | none => rw [np] at step; contradiction
    | some pair =>
      obtain ⟨v, events⟩ := pair
      rw [np] at step; cases step
      exact .of_ttys (congrArg Prod.fst (ExitNotify.parent np))
  · simp only [notify, Bool.false_eq_true, ite_false] at step
    cases hc : s.external.current with
    | none => simp [hc] at step
    | some tid =>
      simp only [hc] at step
      cases pending : s.external.pendingSyscall? tid with
      | some call =>
        simp only [pending] at step
        exact replySyscall_tty all TtyExit.fatalTtys call (census_of_reply pending census)
          (rawNoTtyWrite_of_reply pending safe) step
      | none =>
        simp only [pending] at step
        cases phase : (s.external.task? tid).map Task.phase with
        | none => simp [phase] at step
        | some ph =>
          simp only [phase] at step
          cases ph with
          | exec => exact advance_ttys (TtyExit.finishExec _) step
          | exiting work => exact advance_ttys (TtyExit.advanceExit _ work) step
          | starting context addr =>
            dsimp only at step
            cases run : Syscalls.run s.external answers (Syscalls.Clone.start addr) (Engine.cpuInfo P) with
            | error stop => rw [run] at step; cases stop <;> contradiction
            | ok r =>
              simp only [run, Rseq.guardTransition] at step
              split at step
              · have body := memory_ttys (KernelFrame.start run).memory
                exact .of_ttys ((deliver_ttys TtyExit.fatalTtys step).trans body)
              · contradiction
          | _ => contradiction

end ProvableZdr.Gate.Proof.Quiet
