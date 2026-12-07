import Hkdf.Proofs.ExpandFromPrk.Pads
import ProvableZdr.Gate.Proof.Crypto.Hkdf.ExpandChaining

namespace ProvableZdr.Gate.Proof.Crypto.HkdfRows.Expand
open Prelude X86 X86.Machine X86.UserProcess X86Proofs CryptoBridge LinuxUser LinuxUserProofs
open Hkdf.Proofs Hkdf.Spec.Program Common.SHA256 Common.StackSlots ExpandFromPrk Spec Spec.Gate
attribute [local instance] bodyBindings

private theorem outerSetup : RegisterEffect.Sequence HkdfBody.table 2 0x200012ea GuardOp.live 0x200012f0 GuardOp.live := by
  apply RegisterEffect.Sequence.cons (action := .keep) (target := 0x200012ef) (after := GuardOp.live)
    (by check_register_row) (fun _ h => h)
  exact .cons (action := .keep) (by check_register_row) (fun _ h => h) .stop

abbrev digestTick := 195 + chainSteps false + 2 + 112 + chainSteps true

/-- Both SHA invocations have returned to the wrapper. The outer hash preserves the inner digest and count. -/
theorem digests {e : Edge} {h ret state initial args} (v : EntryView e.after initial)
    (facts : CallFacts .expand args v h ret state) :
    ∃ t, Covered v digestTick t ∧ Running initial t ∧ Arguments initial t ∧ stackPtr t = slot initial 376 ∧
      t.RIP = 0x2000134e ∧ PadDigests initial t args.prk := by
  obtain ⟨_,pre⟩ := facts.valid
  have avoid := (pre.stackSeparation.2 _ (Vector.mem_singleton_self _)).2
  obtain ⟨s,start,running,saved,sp,ip,bytes⟩ := innerEntry v facts
  obtain ⟨u,first,runU,argsU,spU,ipU,ivU,_,bytesU,inner,innerCount⟩ :=
    chain false v facts start running saved sp ip (by simp) bytes
  have outside := (Common.Machine.returnBoundary_valid
    (Common.Machine.supportedMachine_readyToStep (Hkdf.Proofs.Program.SupportedMachine.of_root bodyBindings initial
      facts.machine.2 facts.machine.1)) pre.stack pre.returnAddress).2.2
  obtain ⟨p,q,enter,conditions,iterations,runQ,argsQ,spQ,ipQ,ivQ,frameQ,bytesQ⟩ :=
    outerPadObserved pre.stack avoid runU argsU outside spU ipU ivU bytesU
  obtain ⟨_,_,run⟩ := labeledExpand.1 initial args facts.machine facts.valid
  obtain ⟨_,_,cursor⟩ := keyCursorAtCall .expand args (by decide) v facts.reached facts.endpoint facts.call facts.machine
    facts.valid facts.footprint run
  have atLoop := outerSetup.run (w := .expand) (by decide) v facts.reached facts.endpoint facts.call facts.machine
    facts.valid facts.footprint cursor (first.atPC ipU)
  have pathP := first.1.trans enter
  have atOuter := padPrefix (w := .expand) (by decide) v facts.reached facts.endpoint facts.call facts.machine facts.valid
    facts.footprint cursor .v1012f0 (wrapperPadRows (by simp)) pathP conditions
    (fun _ hit => stackBytesInsideEntry (im := .hkdf) .expand v pre.stack (offset := 192) (by decide) (by decide) hit) atLoop.paired
  obtain ⟨t,last,runT,argsT,spT,ipT,_,frameT,_,outer,outerCount⟩ := chain true v facts
    ⟨pathP.trans iterations,atOuter.paired⟩ runQ argsQ spQ ipQ (fun _ => ivQ) bytesQ
  exact ⟨t,last,runT,argsT,spT,ipT,padDigestsOfFrames pre.stack inner innerCount frameQ frameT outer outerCount⟩

end ProvableZdr.Gate.Proof.Crypto.HkdfRows.Expand
