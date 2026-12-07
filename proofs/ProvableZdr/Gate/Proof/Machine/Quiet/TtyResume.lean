import ProvableZdr.Gate.Proof.Machine.Quiet.ResumeTrace
import ProvableZdr.Gate.Proof.Machine.Quiet.TtyEngineReply
import ProvableZdr.Gate.Proof.Machine.Quiet.TtySteps
import ProvableZdr.Gate.LinuxLemmas.ExternalPipe

namespace ProvableZdr.Gate.Proof.Quiet.Retry
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open ProvableZdr.Gate.Proof.Resume

/-- Frame of the selected wait operations. An interrupt can be chosen even for an in-place wait.
`resumeStep` has no message-batch continuation (`Socket.Msghdr.afterResume` is gone), so
`batch` is the identity continuation that `Trace.selected` keeps. -/
def Act (R : KernelData → KernelData → Prop) {α : Type} (body : SysM α) : Prop :=
  ∀ {ctx last : Context} {v}, body.run ctx = .ok (v,last) → R ctx.kernel last.kernel

structure WaitFrames (R : KernelData → KernelData → Prop) (tid : Tid) (task : Task)
    (entry : SyscallEntry) (w : Wait) : Prop where
  retry : match (waitOperations tid task entry w).resume with
    | .asCurrent op | .signalOnly op => Act R op
    | .inPlace op => Act R op
  interrupt : ∀ op, (waitOperations tid task entry w).interrupt = some op → Act R op
  batch : ∀ out : Outcome, Act R (pure out : SysM Outcome)

theorem WaitFrames.map {R S : KernelData → KernelData → Prop} {tid t e w}
    (ops : WaitFrames R tid t e w) (project : ∀ {k u}, R k u → S k u) : WaitFrames S tid t e w := by
  refine ⟨?_, fun op h {_ _ _} run => project (ops.interrupt op h run), fun out {_ _ _} run => project (ops.batch out run)⟩
  have h := ops.retry
  cases op : (waitOperations tid t e w).resume <;> rw [op] at h <;> exact fun {_ _ _} run => project (h run)

theorem WaitFrames.chosen {R tid task entry w op} (ops : WaitFrames R tid task entry w)
    (choice : ChosenBody tid task entry w op) : Act R op := by
  cases choice with
  | interrupt h => exact ops.interrupt op h
  | retry eq | signal eq =>
    intro ctx last value ran
    have h := ops.retry
    rw [eq] at h
    exact h ran

theorem Trace.tty {k u tid task entry w} (trace : Trace k u tid task entry w)
    (ops : WaitFrames TtyKept tid task entry w) : TtyKept k u := by
  cases trace with
  | inPlace eq first ran last =>
    have h := ops.retry
    rw [eq] at h
    rw [← first, ← last]
    exact h ran
  | selected choice start ran batch rec release =>
    have body := ops.chosen choice ran
    have after := ops.batch _ batch
    have first := TtyKept.of_ttys (congrArg KernelData.ttys start)
    have done_ := (OpenRelease.releaseOpenFilesChecked release).ttys
    cases rec <;> exact first.trans (body.trans (after.trans (.of_ttys done_)))

theorem Sweep.tty {a b} (sweep : Sweep a b) : TtyKept a b := by
  cases sweep with
  | skip => exact .refl _
  | ran before run => exact before ▸ TtyKept.driver run

theorem tty {s u : KernelState} {tid answers es}
    (ops : ∀ t e w, s.external.task? tid = some t → t.phase = .blocked e w → WaitFrames TtyKept tid t e w)
    (ran : Engine.step P s (.resume tid answers) = .next u es) : TtyKept s.external u.external := by
  obtain ⟨t, e, w, g, m, hit, ph, grew, trace, sweep⟩ := edge ran
  have pre : g.ttys = s.external.ttys := by
    apply grew.induct_state (A := fun k => k.ttys = s.external.ttys) rfl
    intro k id start count region _ same
    unfold StackGrowth.grow
    split <;> exact same
  exact ((TtyKept.of_ttys pre).trans (trace.tty (ops t e w hit ph))).trans sweep.tty

end ProvableZdr.Gate.Proof.Quiet.Retry

namespace ProvableZdr.Gate.Proof.Quiet
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs

theorem ttyOutputFrame_of_operations (handlers : CatalogHandlerFrames)
    (waits : ∀ tid t e w, Retry.WaitFrames TtyKept tid t e w) : TtyOutputFrame := by
  intro s d u es ran safe census
  cases d with
  | run => exact run_ttys TtyExit.fatalTtys ran
  | schedule => exact schedule_ttys TtyExit.fatalTtys ran
  | reply => exact reply_tty handlers ran safe census
  | resume => exact Retry.tty (fun t e w _ _ => waits _ t e w) ran
  | network => exact (network_frame ran).1.tty
  | trigger => exact (trigger_frame ran).1.tty
  | externalPipeEnd _ => external_pipe_end
  | reapExternal => exact (reapExternal_frame ran).1.tty

end ProvableZdr.Gate.Proof.Quiet
