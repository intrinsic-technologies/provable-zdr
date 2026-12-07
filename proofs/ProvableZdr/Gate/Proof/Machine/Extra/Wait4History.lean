import ProvableZdr.Gate.Proof.Machine.Extra.Wait4NativeHandlers
import ProvableZdr.Gate.Proof.Machine.HistoryInduction

namespace ProvableZdr.Gate.Proof.Extra.KernelStop
open Spec Spec.Gate LinuxUser LinuxUserProofs

/-- PID 1 never has a stale exact-PID wait in a reached state. -/
theorem pid1NoStaleWait {h : List Edge} {s : KernelState} {w : Cursor} (inv : Invariant installed h s w) :
    ∀ (t : Task) (entry : SyscallEntry) (addr usage : BitVec 64), s.external.task? pid1 = some t →
      t.phase ≠ .blocked entry (.child .stalePid addr usage) :=
  (wait4_history_of_handlers Wait4Handler.native_handlers inv inv.sourceFacts).2

/-- A saved wait4 entry leaves PID 1 only on an edge recording its wait4 result. -/
theorem pid1WaitRelease {h : List Edge} {w : Cursor} (e : Edge) (inv : Invariant installed h e.before w)
    (step : Engine.step P e.before e.decision = .next e.after e.events) :
    ∀ (t : Task) (entry : SyscallEntry), e.before.external.task? pid1 = some t →
      entryOf t.phase = some entry → Engine.syscallNumber entry.context = 61 →
      ∀ t' : Task, e.after.external.task? pid1 = some t' → entryOf t'.phase = none →
        ∃ c, e.call = some c ∧ c.tid = pid1 ∧ c.nr = 61 ∧ c.result.isSome = true :=
  wait4_release_of_handlers Wait4Handler.native_handlers e inv inv.sourceFacts step

end ProvableZdr.Gate.Proof.Extra.KernelStop
