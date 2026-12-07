import ProvableZdr.Gate.Contracts.Wire.Ordinary
import LinuxUserProofs.Step.Effect

namespace ProvableZdr.Gate.Proof.GateCase
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs
open X86 UserProcess X86Proofs
open ProvableZdr.Gate.Contracts.Wire

/-- A quiet decision keeps the cursor and plan and leaves the NSM log silent.
A rejected input has no edge to add to the history. -/
def Quiet (h : List Edge) (s : KernelState) (w : Cursor) (d : Decision) : Prop :=
  match Engine.step P s d with
  | .next u es =>
    let e := Edge.mk s d u es
    Proof.Effect installed h w e w ∧ planned installed (h ++ [e]) w = planned installed h w ∧
      (installed.nsm.observe e).1 = []
  | .reject => True
  | .gap g => g.isEnvironment = true
  | .brokenInvariant _ => False

/-- The result is definitionally the public GatePost. This layer is usable
below Release, which defines the GateCase quantifiers. -/
theorem post_of_quiet {h s w d} (site : Site) (quiet : Quiet h s w d) :
    match Engine.step P s d with
    | .next u es =>
      let e := Edge.mk s d u es
      ∃ v, Proof.Effect installed h w e v ∧
        (planned installed (h ++ [e]) v = planned installed h w ∨
          ∃ f, planned installed (h ++ [e]) v = planned installed h w ++ [f] ∧ site.output = some f.kind) ∧
        ((installed.nsm.observe e).1 ≠ [] → site = .attest)
    | .reject => True
    | .gap g => g.isEnvironment = true
    | .brokenInvariant _ => False := by
  unfold Quiet at quiet
  cases step : Engine.step P s d <;> rw [step] at quiet
  case next u es => exact ⟨w,quiet.1,.inl quiet.2.1,fun nonempty => (nonempty quiet.2.2).elim⟩
  all_goals exact quiet

/-- Local control facts on a register-only instruction's successor. The
wrapper arm additionally identifies the argument registers it preserves. -/
inductive RegisterTarget (s u : KernelState) : Prop where
  | main (interior : Successor.MainInterior u.RIP.toNat) (site : enterSite u = none) : RegisterTarget s u
  | wrapper (same : (s.RIP.toNat ∈ ReleasePC.readWrapper ∧ u.RIP.toNat ∈ ReleasePC.readWrapper) ∨
          (s.RIP.toNat ∈ ReleasePC.writeWrapper ∧ u.RIP.toNat ∈ ReleasePC.writeWrapper))
      (args : ∀ r ∈ [Syntax.Reg.rdi,.rsi,.rdx], u.regValue r = s.regValue r) : RegisterTarget s u

/-- The control cuts for a register-only successor of an actual PID 1 run. -/
theorem register_post {h s w i u} (inv : Invariant installed h s w) (hist : h ≠ [])
    (active : gateUser s) (step : Engine.step P s (.run i) = .next u [])
    {eff : KernelState → X86Proofs.Effect} (held : (eff (attemptState s i.bits)).Holds s u)
    (frame : u.external = (applyWrites s (eff (attemptState s i.bits)).writes).external)
    (registers : ∀ x ∈ (eff (attemptState s i.bits)).writes, x.component.isMem = false)
    (gate : Control.GateInstruction u) (branch : RegisterTarget s u) (off : OutsideCuts u.RIP.toNat) :
    Quiet h s w (.run i) := by
  have ext := frame.trans (applyWrites_external_of_noMem _ s registers)
  have refined : Refinement installed (h ++ [⟨s,.run i,u,[]⟩]) u w := by
    cases branch with
    | main atPC site =>
      exact (Successor.ordinary_registers inv hist active step frame registers held.agrees.rest gate atPC site).2
    | wrapper same args =>
      exact (Successor.wrapper_registers inv hist active step ext held.agrees.rest args gate same).2
  unfold Quiet
  rw [step]
  exact register_effect_away inv hist active ext off refined

end ProvableZdr.Gate.Proof.GateCase
