import ProvableZdr.Gate.Census.FastSite
import ProvableZdr.Gate.Contracts.Receive.WeightsHelpers

namespace ProvableZdr.Gate.Proof.Census.Prov
open Spec Spec.Gate LinuxUser LinuxUser.Machine X86 X86Proofs CallSetup

inductive RegisterRegion where
  | draw | session | output
  deriving DecidableEq

def RegisterRegion.regsKept (family : RegisterRegion) (s u : KernelState) : Prop :=
  match family with
  | .draw => u.regValue .rsp = s.regValue .rsp ∧ u.regValue .rbp = s.regValue .rbp ∧
      u.regValue .r12 = s.regValue .r12 ∧ u.regValue .r13 = s.regValue .r13
  | .session => u.regValue .rbx = s.regValue .rbx
  | .output => u.regValue .r15 = s.regValue .r15

private def untouched (family : RegisterRegion) (cs : List Component) : Prop :=
  match family with
  | .draw => .reg 4 ∉ cs ∧ .reg 5 ∉ cs ∧ .reg 12 ∉ cs ∧ .reg 13 ∉ cs
  | .session => .reg 3 ∉ cs
  | .output => .reg 15 ∉ cs

private theorem fromEffect {family : RegisterRegion} {s u : KernelState} {effect : X86Proofs.Effect}
    (eff : effect.Holds s u) (mask : untouched family effect.components) : family.regsKept s u := by
  cases family with
  | draw => exact ⟨eff.agrees.agree (.reg 4) mask.1 rfl, eff.agrees.agree (.reg 5) mask.2.1 rfl,
      eff.agrees.agree (.reg 12) mask.2.2.1 rfl, eff.agrees.agree (.reg 13) mask.2.2.2 rfl⟩
  | session => exact eff.agrees.agree (.reg 3) mask rfl
  | output => exact eff.agrees.agree (.reg 15) mask rfl

structure RegionRow (family : RegisterRegion) where
  pc : Nat
  keeps : ∀ {h s i u es}, Control.MachineControl h s → Control.selected s → s.RIP = BitVec.ofNat 64 pc →
    Engine.step P s (.run i) = .next u es → family.regsKept s u

private def fast (family) (row : FastEffectSite) (ok : ∀ t, untouched family (row.effect t).components) :
    RegionRow family :=
  ⟨row.pc.toNat, fun m on ip run => fromEffect (row.step m on (by simpa using ip) run).1 (ok _)⟩

private def gate (family) (row : GateEffectSite) (ok : ∀ t, untouched family (row.effect t).components) :
    RegionRow family :=
  ⟨row.pc.toNat, fun m on ip run => fromEffect (row.step m on (by simpa using ip) run).1 (ok _)⟩

def drawFast (row : FastEffectSite) (ok : ∀ t, untouched .draw (row.effect t).components := by
    intro t; exact ⟨of_decide_eq_true rfl,of_decide_eq_true rfl,of_decide_eq_true rfl,of_decide_eq_true rfl⟩) :=
  fast .draw row ok

def drawGate (row : GateEffectSite) (ok : ∀ t, untouched .draw (row.effect t).components := by
    intro t; exact ⟨of_decide_eq_true rfl,of_decide_eq_true rfl,of_decide_eq_true rfl,of_decide_eq_true rfl⟩) :=
  gate .draw row ok

def sessionFast (row : FastEffectSite) (ok : ∀ t, Component.reg 3 ∉ (row.effect t).components := by
    intro t; exact of_decide_eq_true rfl) := fast .session row ok

def outputFast (row : FastEffectSite) (ok : ∀ t, Component.reg 15 ∉ (row.effect t).components := by
    intro t; exact of_decide_eq_true rfl) := fast .output row ok

def RegionRow.jump (family : RegisterRegion) (pc : Nat) (jump : JumpForm)
    (ok : 0x400000 ≤ (BitVec.ofNat 64 pc).toNat ∧ (BitVec.ofNat 64 pc).toNat < 0x407000 ∧
      jump.check (BitVec.ofNat 64 pc) = true) : RegionRow family := by
  refine ⟨pc, ?_⟩
  intro h s i u es m on ip run
  have same := (Receive.jumpForm_step_exact jump m on (ip ▸ ok.1) (ip ▸ ok.2.1) (ip ▸ ok.2.2) run).2.2.1
  cases family <;> simp [RegisterRegion.regsKept, State.regValue, same]

end ProvableZdr.Gate.Proof.Census.Prov
