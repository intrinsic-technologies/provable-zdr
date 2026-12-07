import ProvableZdr.Gate.Proof.Sub.KfSigkill.DflSteps
import ProvableZdr.Gate.Proof.Sub.MTruncate.InitSignals

/-! # Signal dispositions, as one carried fact (`SignalActions`)

Namespace init has no signal action (the G5, `InitSig.InitSignalsEmpty`), and every
group keeps SIGKILL at `SIG_DFL` (`SigkillDfl`). Boot installs both and every accepted step keeps
both, so the pair is carried at every source (`SourceFacts.carried`). The module stays below
`Machine.Invariant`; the form from `inv` alone is in `SignalActionsInv`. -/

namespace ProvableZdr.Gate.Proof.KfSigkill
open Spec Spec.Gate LinuxUser

/-- Init's empty signal table and SIGKILL's default disposition in every group. -/
structure SignalActions (s : KernelState) : Prop where
  init : Sub.MTruncate.InitSig.InitSignalsEmpty s
  sigkill : SigkillDfl s.external

theorem SignalActions.boot {b s} (ok : BootOk installed gateElf b)
    (loaded : sBoot installed gateElf b = some s) : SignalActions s :=
  ⟨Sub.MTruncate.InitSig.boot ok loaded, sigkillDfl_boot loaded⟩

theorem SignalActions.step {h s w d u es} (inv : Invariant installed h s w) (mi : MachineInv s)
    (old : SignalActions s) (step : Engine.step P s d = .next u es) : SignalActions u :=
  ⟨Sub.MTruncate.InitSig.step inv mi old.init step, sigkillDfl_step inv mi old.sigkill step⟩

/-- **Carried.** Both facts hold at the source of every edge. -/
theorem SignalActions.carried {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s) :
    SignalActions s :=
  SourceFacts.carried (X := fun _ s => SignalActions s) (fun ok loaded => SignalActions.boot ok loaded)
    (fun source facts old accepted => SignalActions.step source facts.machine old accepted) inv src

/-- `Survive.InitActionsEmpty`, from the carried pair. -/
theorem SignalActions.initActionsEmpty {s : KernelState} (acts : SignalActions s) :
    Sub.MTruncate.Survive.InitActionsEmpty s.external :=
  acts.init

end ProvableZdr.Gate.Proof.KfSigkill
