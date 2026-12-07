import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.CertifiedRun
import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.Guard.Base
import ProvableZdr.Gate.Census.Prov.Table

/-! # What an ordinary PID-1 gate run leaves to prove at its successor

`RunAfter h s w i u`: the hypotheses of `ordinary_run_machine`, a selected PID 1 at a gate
instruction of `s` that is neither a `SYSCALL`, the terminal wipe nor a certified crypto CALL,
stepping to `u`. What `MachineControl` still needs at `u` is split into fixed statements:

* `ResidueGuard pc`: the framed operand guard at a residue PC (`Guard.residue`); the mechanical
  PCs are closed by the census (`Guard.Fns`) and the glue (`Guard.Glue`).
* `StosAfter`: the active STOS progress at the STOS PCs.
* `DispatchAfter`: the dispatcher values at the clock and call-preparation cuts.

The PID-1 provenance table available at `u` is `Census.Prov.gateTable` (pointer-store objects:
`Census.Prov.pointerStoreAt`); `RunAfter.table` in `Guard.Glue` gives it. -/

namespace ProvableZdr.Gate.Proof.QuietRest.Uncovered
open Spec Spec.Gate LinuxUser LinuxUserProofs

def OperandGuards (s : KernelState) : Prop :=
  ∃ loc, Control.locate s.RIP = some loc ∧ ∀ t, Control.GuardFrame t s →
    ∀ i : StepInputs, Control.guards t.RIP (attemptState t i.bits) loc.body

def dispatcherCut (n : Nat) : Prop :=
  (0x4036d3 ≤ n ∧ n ≤ 0x403761) ∨ n ∈ [0x40398d,0x401547,0x401319,0x403af3,0x40659f]

namespace Guard

/-- An ordinary PID-1 gate run from `s` to `u`, as `ordinary_run_machine` receives it. -/
structure RunAfter (h : List Edge) (s : KernelState) (w : Cursor) (i : StepInputs)
    (u : KernelState) : Prop where
  inv : Invariant installed h s w
  src : SourceFacts h s
  target : MachineInv u
  on : Control.selected s
  gate : Control.GateInstruction s
  step : Engine.step P s (.run i) = .next u []
  cut : CutArrival h s (.run i) u [] w
  ordinary : s.RIP ∉ CallSetup.syscallPCs
  off : s.RIP ≠ 0x4000a7
  notCall : ¬ ∃ row ∈ ReleasePC.cryptoCalls, row.1 = s.RIP.toNat

/-- The framed operand guard at the successor, when it is at `pc`. -/
def ResidueGuard (pc : Nat) : Prop :=
  ∀ {h s w i u}, RunAfter h s w i u → u.RIP.toNat = pc → OperandGuards u

/-- The active STOS progress at a STOS successor. -/
def StosAfter : Prop :=
  ∀ {h s w i u}, RunAfter h s w i u → u.RIP.toNat ∈ ReleasePC.stos →
    ∃ start count byte, Control.StosProgress (h ++ [⟨s,.run i,u,[]⟩]) u
      (Machine.ThreadContext.capture u) start count byte

/-- The dispatcher values at the clock and call-preparation cuts. -/
def DispatchAfter : Prop :=
  ∀ {h s w i u}, RunAfter h s w i u → dispatcherCut u.RIP.toNat → Control.DispatcherFrame u

end Guard
end ProvableZdr.Gate.Proof.QuietRest.Uncovered
