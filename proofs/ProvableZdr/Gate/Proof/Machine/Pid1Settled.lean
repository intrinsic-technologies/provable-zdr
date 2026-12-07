import ProvableZdr.Gate.Proof.ParentProcess
import ProvableZdr.Gate.LinuxLemmas.LoadInit

/-! # PID 1's task between decisions

`Pid1Settled t` is what holds of PID 1's task in every reached state: it has no registered rseq
area and no rseq refresh requested, and its phase is one the gate's own execution reaches: user
mode, a pending or blocked call, a trap being handled, or parked by the scheduler. It is never a
starting clone, in an exit stage, finishing an `execve`, or an interrupted call. -/

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUserPrelude

/-- The phases PID 1 is in between decisions. -/
def GoodPhase : Task.Phase → Prop
  | .user | .syscall _ | .trapped _ | .blocked _ _ | .parked _ => True
  | _ => False

structure Pid1Settled (t : Task) : Prop where
  rseq : t.rseq = none
  notify : t.rseqNotify = false
  phase : GoodPhase t.phase

namespace Pid1Settled

/-- A settled task carries no exit work. -/
theorem idle {t : Task} (settled : Pid1Settled t) : t.exitWork = none := by
  have good := settled.phase
  unfold Task.exitWork
  cases phase : t.phase <;> rw [phase] at good <;> first | rfl | exact good.elim

/-- A move to another good phase. -/
theorem move {t : Task} (settled : Pid1Settled t) (phase : Task.Phase) (good : GoodPhase phase) :
    Pid1Settled {t with phase := phase} :=
  ⟨settled.rseq, settled.notify, good⟩

/-- The scheduler's refresh request: with no registered area there is none. -/
theorem refresh {t : Task} (settled : Pid1Settled t) : Pid1Settled (Rseq.scheduleRefresh t) :=
  ⟨settled.rseq, by simp [Rseq.scheduleRefresh, settled.rseq], settled.phase⟩

theorem clear {t : Task} (settled : Pid1Settled t) : Pid1Settled (Rseq.clear t) :=
  ⟨rfl, rfl, settled.phase⟩

theorem unnotify {t : Task} (settled : Pid1Settled t) :
    Pid1Settled {t with rseqNotify := false} :=
  ⟨settled.rseq, rfl, settled.phase⟩

end Pid1Settled

/-- PID 1's task is settled. -/
def Pid1SettledPhase (s : KernelState) : Prop :=
  ∀ t, s.external.task? pid1 = some t → Pid1Settled t

/-- PID 1's settled phase excludes the image-loading phase.  This is the exact
statement consumed by the receive-site census. -/
theorem Pid1SettledPhase.not_exec {s : KernelState} (phase : Pid1SettledPhase s)
    {t : Task} (found : s.external.task? pid1 = some t) : t.phase ≠ .exec := by
  intro exec
  have good := (phase t found).phase
  rw [exec] at good
  exact good.elim

/-! ## Boot -/

private theorem loader_settled {p exe argv envp cfg boot choice s}
    (loaded : (Loader.loadInit p exe argv envp cfg boot choice).toOption = some s) :
    ∃ t, s.external.task? pid1 = some t ∧ t.rseq = none ∧ t.rseqNotify = false ∧
      t.phase = .user := by
  obtain ⟨_, rfl⟩ := LinuxLemmas.loadInit_build loaded
  exact ⟨_, rfl, rfl, rfl, rfl⟩

theorem boot_pid1_phase {b s} (loaded : sBoot installed gateElf b = some s) :
    Pid1SettledPhase s := by
  unfold sBoot at loaded
  cases image : readExecutable gateElf with
  | error err => simp [image, Except.toOption] at loaded
  | ok exe =>
    simp only [image, Except.toOption] at loaded
    obtain ⟨t0, found, rseq, notify, phase⟩ := loader_settled (p := P) (exe := exe)
      (argv := b.arguments) (envp := b.environmentOptions) (choice := b.choice) loaded
    intro t got
    cases Option.some.inj (found.symm.trans got)
    exact ⟨rseq, notify, by rw [phase]; trivial⟩

/-! ## A reply with no pending call -/

/-- While PID 1 is current and settled with no pending call, a reply has no accepted step: the
exit, exec and start stages are phases a settled task is not in. This makes
the `NoCallSilent.stage` vacuous. -/
theorem reply_rejected_of_settled {p : Machine.Platform} {s : KernelState}
    {answers : List Syscalls.Answer} (current : s.external.current = some pid1)
    (phase : Pid1SettledPhase s) (idle : s.external.pendingSyscall? pid1 = none) :
    Engine.step p s (.reply answers) = .reject := by
  simp only [Engine.step, current, Option.isNone_some, Bool.false_and, Bool.false_eq_true,
    ite_false, idle]
  cases found : s.external.task? pid1 with
  | none => rfl
  | some t =>
    have good := (phase t found).phase
    simp only [Option.map_some]
    cases ph : t.phase <;> rw [ph] at good <;> first | rfl | exact good.elim

end ProvableZdr.Gate.Proof
