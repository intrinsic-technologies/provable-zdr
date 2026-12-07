import Hkdf.Proofs.ExpandFromPrk.ArrayPre
import ProvableZdr.Gate.Proof.Crypto.Hkdf.ExpandPacked
import ProvableZdr.Gate.Proof.Crypto.Hkdf.ExpandReturn

namespace ProvableZdr.Gate.Proof.Crypto.HkdfRows.Expand
open Prelude X86 X86.Machine X86.UserProcess X86Proofs CryptoBridge LinuxUser LinuxUserProofs
open Hkdf.Proofs Hkdf.Spec.Program Common.Machine ExpandFromPrk Spec Spec.Gate
attribute [local instance] bodyBindings

/-- A physical run of the nested expand body, ending at the wrapper's status conversion. -/
def BodyRows : Prop :=
  ∀ (args : ExpandArgs) {h} {e : Edge} {ret state initial} (v : EntryView e.after initial)
    (facts : CallFacts .expand args v h ret state) {c} (core : ReadyBody initial c args.prk)
    (p : Vector (BitVec 64) 5),
    let inputs := expandInputs p args.suite args.label args.info args.length
    ValidExpandCall Extracted.hkdfSha256ExpandAddress hkdfSha256ExpandMinStackBytes initial args.prk inputs args.length →
    NewExpand.ArrayPre c (returnBoundary initial) args.prk inputs args.length →
    Covered v bodyTick c →
    ∃ tick d, Covered v tick d ∧ NewExpand.ExpandResult c d (returnBoundary initial)
      args.prk (concatenation inputs) args.length

theorem hmacOfBodyRows (body : BodyRows) : HmacReturnRows .expand 0x2000129a := by
  intro args h e ret state initial v facts first fuel final _ run
  obtain ⟨p,pre⟩ := facts.valid
  have supported := Hkdf.Proofs.Program.SupportedMachine.of_root bodyBindings initial facts.machine.2 facts.machine.1
  have outside := (Common.Machine.returnBoundary_valid (supportedMachine_readyToStep supported) pre.stack pre.returnAddress).2.2
  have enough : 32 ≤ args.prk.size := Nat.le_of_eq facts.observed.2.1.symm
  obtain ⟨c,paired,core⟩ := bodyEntry v facts
  obtain ⟨tick,d,completed,result⟩ := body args v facts core p pre
    (bodyArrayPre pre enough facts.machine.1.stringStride outside core) paired
  intro j r q k lo hi here i
  exact rowsAfterBody v facts core pre result completed run lo hi here i

end ProvableZdr.Gate.Proof.Crypto.HkdfRows.Expand
