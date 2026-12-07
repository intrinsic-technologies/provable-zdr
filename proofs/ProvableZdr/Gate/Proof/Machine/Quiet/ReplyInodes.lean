import ProvableZdr.Gate.Proof.Machine.Quiet.RunInodes

namespace ProvableZdr.Gate.Proof.Quiet
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs Retry

/-- A restart code completes to one of two gaps (`completeSyscall`'s clone-restart split). -/
private theorem gap_ite_next {c : Prop} [Decidable c] {a b u es}
    (step : (if c then Step.Result.gap a else Step.Result.gap b) = .next u es) : False := by
  split at step <;> cases step

/-- On all five raw outcomes, completion and any subsequent signal delivery preserve sealed inodes. -/
theorem completeFiles (mem : MemoryInodes) (cpu : CpuInodes) {s u : KernelState} {tid r es}
    (step : Engine.completeSyscall P s tid r = .next u es) : FileEffect r.kernel u.external := by
  unfold Engine.completeSyscall Rseq.guardTransition at step
  dsimp +zetaHave only at step
  split at step <;> try cases step
  cases out : r.outcome with
  | returns val =>
    simp only [out] at step
    split at step
    · exact (gap_ite_next step).elim
    cases caller : r.kernel.pendingSyscall? tid with
    | none => simp [caller] at step
    | some c =>
      simp only [caller] at step
      apply FileEffect.trans _ (deliverFiles mem cpu step)
      exact .of_tables rfl
  | executes entry sp =>
    simp only [out] at step
    split at step <;> try cases step
    split at step <;> try cases step
    apply FileEffect.trans _ (deliverFiles mem cpu step)
    exact .of_tables rfl
  | restores ctx a =>
    simp only [out] at step
    cases caller : r.kernel.pendingSyscall? tid with
    | none => simp [caller] at step
    | some c =>
      simp only [caller] at step
      split at step <;> try cases step
      rename_i restored saved
      apply FileEffect.trans _ (deliverFiles mem cpu step)
      have eq := restoreFp_external saved
      rw [eq]
      exact .of_tables rfl
  | blocked =>
    simp only [out] at step
    split at step
    · cases step; exact .of_tables rfl
    · split at step <;> try cases step
      split at step <;> cases step
      exact .of_tables rfl
  | exits =>
    simp only [out] at step
    split at step <;> cases step; exact .refl _

abbrev Alive (k : KernelData) : Prop := ∃ t, k.task? pid1 = some t ∧ t.exitWork = none

/-- The raw handler's live-init premise, on the kernel each pending call's handler returns. At
reached states it is part of `Fields.Pid1.replyHandler`. -/
def HandlerAlive (k : KernelData) : Prop :=
  ∀ {tid answers result} (call : KernelData.PendingSyscall k tid), k.pendingSyscall? tid = some call →
    Syscalls.execute k (Engine.syscallNumber call.entry.context) (Engine.syscallArguments call.entry.context)
      answers (Engine.cpuInfo P) = .ok result → Alive result.kernel

theorem killedEffect {s u : KernelState} (mem : MemoryInodes) {pid status es forced out}
    (ran : (privconst% LinuxUser.Engine LinuxUser.Engine.killProcessStep) s pid status es forced = .next u out) :
    FileEffect s.external u.external := by
  have post := fatalFiles mem s.external s pid status es forced (.refl _)
  rw [ran] at post
  exact post

theorem trappedEffect {s u : KernelState} (mem : MemoryInodes) (cpu : CpuInodes)
    (tid act info) {out} (ran : (match Engine.enterHandler P s tid Signal.SIGSYS act info [] with
      | .next v events => Engine.deliverSignals P v tid events
      | r => r) = .next u out) : FileEffect s.external u.external := by
  cases entered : Engine.enterHandler P s tid Signal.SIGSYS act info [] with
  | next v es =>
    rw [entered] at ran
    exact (enterFiles mem cpu entered).trans (deliverFiles mem cpu ran)
  | _ => rw [entered] at ran; contradiction

end ProvableZdr.Gate.Proof.Quiet
