import ProvableZdr.Gate.Contracts.Attempt.Premises

/-! # `KilledOrLoader`, split by how the child ends

The three `KilledOrLoader` fields of `ForkFacts` (`pendingExit`, `untilOutcome`, `blockedExit`)
each say that on some window of the attempt's edges every exit of the child is the gate's SIGKILL
or the loader death the statement names. An exit status is a voluntary exit or a fatal signal, so
on a window the claim is exactly two facts about the forked gate copy:

* `NoVoluntaryExit`: it publishes no `.exited` status there. The copy reaches `exit_group` only
  after its marker write returns, which is the first pre-exec outcome.
* `FatalOnlyKill`: a fatal signal there is SIGKILL, or the loader death. The copy's own
  instructions raise no fault, nothing but PID 1's `kill(child, 9)` signals it
  (`permittedCall`), and the kernel loader's failure after the point of no return is the named
  loader death.

Both are facts about the child's code path between `fork` and `execve`; neither is proved here. -/

namespace ProvableZdr.Gate.Contracts.Attempt
open ProvableZdr.Spec ProvableZdr.Spec.Gate LinuxUser LinuxUserPrelude

def NoVoluntaryExit (tid : Tid) (es : List Edge) : Prop :=
  ∀ e ∈ es, ∀ code, Event.exit tid.toProcessId (.exited code) ∉ e.events

def FatalOnlyKill (tr : Trace) (q : Attempt) (tid : Tid) (es : List Edge) : Prop :=
  ∀ e ∈ es, ∀ sig core, Event.exit tid.toProcessId (.killed sig core) ∈ e.events →
    sig = Signal.SIGKILL ∨ LoaderDeathFor tr q

theorem killedOrLoader_of_split {tr : Trace} {q : Attempt} {tid : Tid} {es : List Edge}
    (stays : NoVoluntaryExit tid es) (fatal : FatalOnlyKill tr q tid es) :
    KilledOrLoader tr q tid es := by
  intro e member st seen
  cases st with
  | exited code => exact (stays e member code seen).elim
  | killed sig core =>
    rcases fatal e member sig core seen with kill | loader
    · exact .inl ⟨core, by rw [kill]⟩
    · exact .inr loader

end ProvableZdr.Gate.Contracts.Attempt
