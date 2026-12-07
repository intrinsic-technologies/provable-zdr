import ProvableZdr.Gate.Proof.Machine.Extra
import ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Launch.Interface
import ProvableZdr.Gate.Proof.Launch.AttemptMonitorHistory

/-! # S1 `Pid1ChildWaits`: with another task alive, a blocked PID 1 sleeps or waits for it

Engine-replay's `AdvancePid1Resume` (`Machine/Extra/EngineReplay/ParentResume.lean`) takes S1.

The proof goes by the wait PID 1 is blocked on.
* `.sleep` and `.child` are the conclusion.
* Every other wait fixes the issuing number to `read`, `write`, `writev`, `pause` or `connect`
  (`KernelStop.pid1WaitArgs`, plus `Coverage.SendWaitNumber` for a vsock send, which keeps the
  scalar write's entry): `blocked_number`.
* `LiveChildBlockedSite` places such a call at the launch site after the prepare code. There
  `PostForkNumbers` leaves only `read` (0).
* A launch `read` is `MarkerReadSite` or `OutputReadSite`, and both put `q.waited = some _` on
  the active attempt. The monitor's child (`Launch.activeChild`) is then `none`, which is
  `outstandingChild h` (`Launch.outstandingChild_eq_active`), and `ChildLifetime.domain` leaves
  no task other than PID 1.

`LiveChildBlockedSite` is the one premise no interface supplies. `ChildLifetime.parent` does not
give it: it constrains PID 1 only while selected in user mode, and `ChildWindow` contains all of
`gate_main` and `gate_stop` (`0x400000..0x4011a0`), so it holds every header except the
`gate_main` read header (`ChildTrack`'s `HeaderNoChild`) and those outside the window. -/

namespace ProvableZdr.Gate.Proof.Sub.ChildReadEnds
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open ProvableZdr.Gate.Proof Pid1OpenSites.Launch

/-- S1 (the statement). While another task exists, PID 1 blocks only in a sleep or in
a `wait4`. -/
def Pid1ChildWaits : Prop :=
  ∀ {h s w tid t task entry wait}, Invariant installed h s w → SourceFacts h s → tid ≠ pid1 →
    s.external.task? tid = some t → s.external.task? pid1 = some task →
    task.phase = .blocked entry wait →
    (∃ sl, wait = .sleep sl) ∨ ∃ tg a u, wait = .child tg a u

/-- A blocked PID 1 that is neither sleeping nor waiting for a child was issued as a `read`,
`write`, `writev`, `pause` or `connect`. -/
theorem blocked_number {h s task entry wait} (src : SourceFacts h s)
    (found : s.external.task? pid1 = some task) (phase : task.phase = .blocked entry wait)
    (noSleep : ∀ sl, wait ≠ .sleep sl) (noChild : ∀ tg a u, wait ≠ .child tg a u) :
    (Engine.syscallNumber entry.context).toNat ∈ [0, 1, 20, 34, 42] := by
  have args := src.extra.stop.pid1WaitArgs found phase
  have send := src.machine.pid1Ctx.sendWaitNumber
  cases wait with
  | child tg a u => exact (noChild tg a u rfl).elim
  | sleep sl => exact (noSleep sl rfl).elim
  | socket sw =>
    cases sw with
    | vsock v =>
      cases v with
      | send it =>
        rw [send entry it ⟨task, found, phase⟩]
        decide
      | receive it =>
        obtain ⟨nr, _⟩ := args
        rw [nr]
        decide
      | connect f =>
        change Engine.syscallNumber entry.context = 42 at args
        rw [args]
        decide
  | pipeRead f a n =>
    obtain ⟨nr, _⟩ := args
    rw [nr]
    decide
  | pipeReadv => exact args.elim
  | pipeWrite =>
    change Engine.syscallNumber entry.context = 1 at args
    rw [args]
    decide
  | pipeWritev =>
    change Engine.syscallNumber entry.context = 20 at args
    rw [args]
    decide
  | pause =>
    change Engine.syscallNumber entry.context = 34 at args
    rw [args]
    decide
  | _ => exact args.elim

/-- An active attempt that has collected its child leaves no task other than PID 1. -/
theorem alone_of_waited {h s w i q status tid} (inv : Invariant installed h s w)
    (atQ : Active h i q) (waited : q.waited = some status) (other : tid ≠ pid1) :
    s.external.task? tid = none := by
  have none : outstandingChild h = none := by
    rw [Launch.outstandingChild_eq_active installed h inv.endpoint.monitor]
    simp [Launch.activeChild, atQ.1, atQ.2, waited]
  have domain := inv.endpoint.refined.lifetime.domain
  rw [none] at domain
  cases found : s.external.task? tid with
  | none => rfl
  | some t =>
    have mem := domain.task tid
      (Std.TreeMap.mem_iff_isSome_getElem?.mpr (Option.isSome_of_eq_some found))
    rcases mem with same | bad
    · exact (other same).elim
    · cases bad

end ProvableZdr.Gate.Proof.Sub.ChildReadEnds
