import ProvableZdr.Gate.Proof.Machine.ChildCaseSteps
import ProvableZdr.Gate.Proof.Machine.Pid1Slots
import ProvableZdr.Gate.Proof.Files.OpenTables
import ProvableZdr.Gate.Proof.Sub.Port.BootLedger.MarkerCalls.Fresh

/-! # Boot ledger: the frame of PID 1's reply

For a PID-1 reply whose handler returns a value:

* `returns_pending`: the completion found PID 1 still pending in the handler's kernel;
* `closed_frame`: for a number with a proved handler leaf (`closedReplyNumbers`), PID 1 stays the
  only task, no new descriptor appears (`Pid1SlotsBack`), and PID 1 is not left waiting;
* `open_frame`: the same task facts for an `open`. -/

namespace ProvableZdr.Gate.Proof.Boot
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Machine CallSetup

namespace K2a

/-- A completion of a returned value needs the caller still pending in the handler's kernel. -/
theorem returns_pending {s u : KernelState} {r : Syscalls.Result} {t es v}
    (out : r.outcome = .returns v) (done_ : Engine.completeSyscall P s t r = .next u es) :
    ∃ c : KernelData.PendingSyscall r.kernel t, r.kernel.pendingSyscall? t = some c := by
  unfold Engine.completeSyscall Rseq.guardTransition at done_
  split at done_
  case isFalse => cases done_
  simp only [out] at done_
  -- lean-x86: a restart code is a gap on both sides of the clone-restart test.
  have gapIte : ∀ (c : Prop) {_ : Decidable c} (a b),
      (if c then Step.Result.gap a else Step.Result.gap b) ≠ Step.Result.next u es := by
    intro c _ a b
    by_cases hc : c <;> simp [hc]
  split at done_
  · exfalso
    repeat' (first | contradiction | exact gapIte _ _ _ done_ | split at done_)
  · cases p : r.kernel.pendingSyscall? t with
    | none => simp [p] at done_
    | some c => exact ⟨c, rfl⟩

/-- PID 1 is not waiting after a completion that keeps `ChildKept` from a handler kernel in
which it is still pending. -/
theorem not_waiting {s u : KernelState} {r : Syscalls.Result} {es v}
    (kept : ChildKept r.kernel u.external) (out : r.outcome = .returns v)
    (done_ : Engine.completeSyscall P s pid1 r = .next u es) :
    ∀ t, u.external.task? pid1 = some t → ∀ e, ¬ ChildWaiting t.phase e := by
  intro t found e waiting
  obtain ⟨old, was, _, _, _, waits, _⟩ := kept.tasks pid1 t found
  obtain ⟨c, _⟩ := returns_pending out done_
  obtain ⟨_, look, phase⟩ := pendingSyscall_lookup c
  cases Option.some.inj (was.symm.trans look)
  rcases waits e waiting with ⟨w, h⟩ | ⟨code, h⟩ <;> rw [phase] at h <;> cases h

/-- The frame of a returned PID-1 reply with a proved handler leaf. -/
theorem closed_frame {h s w u es answers nr raw r} (inv : Invariant installed h s w)
    (mi : MachineInv s) (only : VM.OnlyTask s pid1) (p : KernelData.PendingSyscall s.external pid1)
    (not16 : nr ≠ 16) (member : nr.toNat ∈ closedReplyNumbers)
    (ran : Syscalls.execute s.external nr raw answers (Engine.cpuInfo P) = .ok r)
    (done_ : Engine.completeSyscall P s pid1 r = .next u es) {v} (out : r.outcome = .returns v) :
    VM.OnlyTask u pid1 ∧ Pid1SlotsBack s.external u.external ∧
      ∀ t, u.external.task? pid1 = some t → ∀ e, ¬ ChildWaiting t.phase e := by
  have ready := Files.DeliveryReady.of_process inv.endpoint.pid1Process mi.defaultActions
  obtain ⟨handled, ordinary⟩ := Handlers.closed ready mi.sockets (KernelFrame.callerTargets mi p)
    (fun n16 => (not16 n16).elim) member ran
  have completion := ChildKept.complete (handled.ready ready)
    (by first | exact ordinary.1 | exact ordinary) done_
  refine ⟨fun t task found => ?_, (Pid1SlotsBack.of_replied handled.replied).trans
    (Pid1SlotsBack.of_kept completion), not_waiting completion out done_⟩
  obtain ⟨old, was, _⟩ := completion.tasks t task found
  obtain ⟨old', was', _⟩ := handled.replied.tasks t old was
  exact only t old' was'

/-- The task frame of a PID-1 `open` reply. -/
theorem open_frame {h s w u es answers r} (inv : Invariant installed h s w)
    (mi : MachineInv s) (only : VM.OnlyTask s pid1) (p : KernelData.PendingSyscall s.external pid1)
    (number : Engine.syscallNumber p.entry.context = 2)
    (ran : Syscalls.execute s.external (Engine.syscallNumber p.entry.context)
      (Engine.syscallArguments p.entry.context) answers (Engine.cpuInfo P) = .ok r)
    (done_ : Engine.completeSyscall P s pid1 r = .next u es) :
    (∃ v, r.outcome = .returns v) ∧ r.kernel.tasks = s.external.tasks ∧ VM.OnlyTask u pid1 ∧
      ChildKept r.kernel u.external ∧
      ∀ t, u.external.task? pid1 = some t → ∀ e, ¬ ChildWaiting t.phase e := by
  have eff := ChildCases.childReplyOpenInit inv mi p number ran
  have completion := ChildKept.complete eff.ready eff.kept done_
  have ran2 := ran
  rw [number] at ran2
  obtain ⟨tasks, _, v, out⟩ := Files.open_dispatch_tables ran2
  refine ⟨⟨v, out⟩, tasks, fun t task found => ?_, completion, not_waiting completion out done_⟩
  obtain ⟨old, was, _⟩ := completion.tasks t task found
  exact only t old (by simpa only [KernelData.task?, tasks] using was)

end K2a
end ProvableZdr.Gate.Proof.Boot
