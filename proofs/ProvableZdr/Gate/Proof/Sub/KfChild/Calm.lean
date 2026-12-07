import ProvableZdr.Gate.Proof.Machine.KernelFrame.SignalScan
import ProvableZdr.Gate.Proof.Machine.Child
import ProvableZdr.Gate.Proof.ProcFrames

/-! # Engine-calm rows (the child-quiet signal footprint)

`CalmRow k id` is the body of `EngineQuiet` for one task row, without the executable test: an
active task in an undecided group with no queued `SIGKILL` (private or shared) has no pending
signal (`Task.signalPending = sharedSignalWake || unblocked private signals`). `CalmRows E k`
asks it of every row in `E`, and `EngineQuiet s` is `CalmRows (EngineAt s) s.external`.

The two step leaves split into three pieces:
- (a) `DeliveryCalm` (`delivery_calm`, `Delivery.lean`): default delivery leaves the delivering task
  calm. Under `Files.DeliveryReady` every unblocked signal it takes is dropped (ignored, or
  dropped by an unkillable init) or kills its group (`killProcessStep`), and the scan's fuel,
  the length of both queues, covers every entry.
- (b) `engineQuiet_reply_of_delivery` (`QuietReply.lean`): the reply step, from (a).
- (c) `engineQuiet_resume` (`QuietResume.lean`): the resume step.

The handler and retry walks follow the MaskSteps pattern: `Machine/Fields/MasksAction.lean`
(`Rows`, `Masked`, `Safe`, `mask_walk`, `Safe.signal`, `Safe.block`, the `fatal` helper), then
`MasksTransfer.lean`, `MasksReplyIO.lean`, `MasksReplyFile.lean`, `MasksReplySimple.lean`,
`MasksReplyKill.lean`, `MasksReply.lean` and `MasksResume.lean`, with `MaskSteps.Rows`
replaced by `CalmRows E` for the fixed set `E = EngineAt s` of the source's engine rows.
Every primitive with a `SetterFrame` lemma keeps `CalmRows E` (`CalmRows.setter`). The
exceptions are: blocking (phase only), `SIGKILL` from PID 1's `kill` (queues `SIGKILL` or
commits the group), group exit (`groupExit` set), the caller's own `SIGPIPE` (`Tkill.send`
with the caller current: unblocked and default is fatal, ignored is dropped, blocked is queued
and stays masked), and `SIGXFSZ`, which only a regular-file write sends, so never the engine
(its writes go to descriptors 1 and 2, pipes by `ChildEngineFds`). -/

namespace ProvableZdr.Gate.Proof.Sub.KfChild
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs

/-- The `EngineQuiet` clause for the row `id` of `k`. -/
def CalmRow (k : KernelData) (id : Tid) : Prop :=
  ∀ task proc, k.task? id = some task → k.process? task.process = some proc →
    task.exitWork = none → proc.groupExit = none →
    (∀ info, info ∈ task.pendingSignals ∨ info ∈ proc.sharedPending →
      info.number ≠ Signal.SIGKILL) →
    task.signalPending = false

/-- Every row of `E` is calm. -/
def CalmRows (E : Tid → Prop) (k : KernelData) : Prop :=
  ∀ id, E id → CalmRow k id

/-- The engine rows of a state: not PID 1, running the engine image. -/
def EngineAt (s : KernelState) (id : Tid) : Prop :=
  id ≠ pid1 ∧ childExecutable s id = some 4

theorem CalmRows.of_quiet {s : KernelState} (quiet : EngineQuiet s) :
    CalmRows (EngineAt s) s.external :=
  fun id engine task proc row group active live clean =>
    quiet id task proc engine.1 row engine.2 group active live clean

theorem quiet_of_calm {u : KernelState} (calm : ∀ id, EngineAt u id → CalmRow u.external id) :
    EngineQuiet u :=
  fun id task proc child row engine group active live clean =>
    calm id ⟨child, engine⟩ task proc row group active live clean

/-- Rows whose signal view is unchanged stay calm. -/
theorem CalmRow.setter {k u : KernelData} {id : Tid} (old : CalmRow k id) (frame : SetterFrame k u) :
    CalmRow u id := by
  intro t p row group active live clean
  have taskEq := frame.tasks id
  rw [row, Option.map_some] at taskEq
  obtain ⟨b, before, eq⟩ := Option.map_eq_some_iff.mp taskEq.symm
  obtain ⟨process, work, pending, wake, mask⟩ :
      b.process = t.process ∧ b.exitWork = t.exitWork ∧ b.pendingSignals = t.pendingSignals ∧
      b.sharedSignalWake = t.sharedSignalWake ∧ b.blockedSignals = t.blockedSignals := by
    simpa only [taskSignalView, Prod.mk.injEq] using eq
  have groupEq := frame.processes t.process
  rw [group, Option.map_some] at groupEq
  obtain ⟨g, prior, eq⟩ := Option.map_eq_some_iff.mp groupEq.symm
  obtain ⟨shared, exiting, _⟩ :
      g.sharedPending = p.sharedPending ∧ g.groupExit = p.groupExit ∧ _ := by
    simpa only [processSignalView, Prod.mk.injEq] using eq
  have calm := old b g before (process ▸ prior) (work.trans active) (exiting.trans live)
    (by simpa only [pending, shared] using clean)
  simpa only [Task.signalPending, Task.unblockedSignals, wake, pending, mask] using calm

theorem CalmRows.setter {E : Tid → Prop} {k u : KernelData} (old : CalmRows E k)
    (frame : SetterFrame k u) : CalmRows E u :=
  fun id mem => (old id mem).setter frame

/-- (a) Default delivery leaves the delivering task calm. -/
def DeliveryCalm : Prop :=
  ∀ (p : Machine.Platform) (s u : KernelState) (t : Tid) (es out : List Event)
    (intr : Option (BitVec 64 × Syscalls.Errno)) (growth : Signal.Frame.Growths),
    Files.DeliveryReady s.external → Engine.deliverSignals p s t es intr growth = .next u out →
    CalmRow u.external t

end ProvableZdr.Gate.Proof.Sub.KfChild
