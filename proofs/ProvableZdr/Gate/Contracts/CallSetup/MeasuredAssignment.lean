import ProvableZdr.Gate.Contracts.CallSetup.ForwardField
import ProvableZdr.Gate.Contracts.CallSetup.RegisterPath

namespace ProvableZdr.Gate.Proof.CallSetup
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86Proofs X86.UserProcess CryptoBridge

/-- Architectural GPR results for one measured assignment. This also permits
instructions such as XOR that change arithmetic flags in addition to the GPR. -/
def Assignment (r : Syntax.Reg) (src : RegisterSource) (s u : KernelState) : Prop :=
  ∀ g, u.regValue g = if g = r then src.value s else s.regValue g

structure AssignmentRule where
  pc : Nat
  dest : Syntax.Reg
  source : RegisterSource
  run : ∀ {h s i u es}, Control.MachineControl h s → Control.selected s → s.RIP.toNat = pc →
    Engine.step P s (.run i) = .next u es → u.external = s.external ∧ Assignment dest source s u

/-- A checked register-only x86 effect at its release bytes. -/
def AssignmentRule.ofModel (pc : Nat) (dest : Syntax.Reg) (src : RegisterSource)
    (bytes : List UInt8) (effect : KernelState → X86Proofs.Effect)
    (code : ∀ x ∈ codeRange (BitVec.ofNat 64 pc) bytes, x ∈ Img.code)
    (free : refusalFree bytes = true) (range : 0x400000 ≤ pc ∧ pc < 0x407000 ∧ pc ∉ ReleasePC.repeatString)
    (short : bytes.length < 2^32)
    (safe : ∀ s bits, (applyWrites s (effect (attemptState s bits)).writes).external = s.external)
    (assigned : ∀ s i u, (effect (attemptState s i)).Holds s u → Assignment dest src s u)
    (models : ∀ i : StepInputs, StepEffectAt i.tsc i.pageFaultPresent (fun t => t.RIP = BitVec.ofNat 64 pc)
        (codeRange (BitVec.ofNat 64 pc) bytes) effect ∧ StepExactAt i.tsc i.pageFaultPresent
        (fun t => t.RIP = BitVec.ofNat 64 pc) (codeRange (BitVec.ofNat 64 pc) bytes) effect) : AssignmentRule := by
  refine ⟨pc,dest,src,?_⟩
  intro h s i u es m sel whereAt step
  obtain ⟨ref,user,_⟩ := m.user sel
  have ready := (m.gateAt sel (whereAt ▸ range.1) (whereAt ▸ range.2.1)).ready (whereAt ▸ range.2.2) i
  have ip : s.RIP = BitVec.ofNat 64 pc := by rw [←whereAt]; simp
  have fetch := m.fetch sel code
  have text : CodeIn (codeRange s.RIP bytes) s := ip ▸ fetch
  obtain ⟨encoded,low⟩ := codeAt_of_codeIn text (refusalFree_ne_nil free) short
  obtain ⟨v,ran,_,holds,kernel⟩ := engineStep_of_stepExact s pid1 ref i user ready
    (models i).1 (models i).2 fetch ip (refusal_of_codeAt s bytes free encoded low)
  cases (Step.Result.next.inj (ran.symm.trans step)).1
  exact ⟨kernel.trans (safe s i.bits),assigned _ _ _ holds⟩

end ProvableZdr.Gate.Proof.CallSetup
