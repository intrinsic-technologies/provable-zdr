import ProvableZdr.Gate.CryptoBridge.Walk.ChoiceCall
import ProvableZdr.Gate.CryptoBridge.Walk.PublicCompare
import P256.Proofs.PublicKeyWrapper.Compute.Tag.RangeBranch
import P256.Proofs.PublicKeyWrapper.Compute.Tag.Choice
import P256.Proofs.PublicKeyWrapper.Model

namespace ProvableZdr.Gate.CryptoBridge.P256Body
open Proof Proof.Crypto Spec Spec.Gate Prelude X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open P256.Proofs.Program P256.Proofs.PublicKeyWrapper
attribute [local instance] bodyBindings

/-- All public-key inputs accepted by the raw call contract pass the curve
order check. Pair its nested Choice CALL and its conditional branch on the same RAM. -/
theorem publicRangeBranch {h e ret state initial input f g n m}
    (v : EntryView e.after initial) (rc : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall .p256 e ret) (entry : e.after.RIP.toNat = publicOp.entry) (machine : MachineReady initial)
    (valid : publicOp.valid initial input) (obs : publicOp.observed e.after input) (fp : Footprint v .p256)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after) :
    ∃ b d, Compute.Tag.ComparedState initial b input ∧ Advances (returnBoundary initial) 314 initial d ∧
      State initial d 344 ∧ d.RIP = 0x101f00 ∧
      AgreesExcept (Compute.Tag.choiceClobbers initial ++ [.flags,.rip]) b d ∧ PublicAt v 314 0x101f00 := by
  obtain ⟨b,path,compared,base⟩ := publicCompared v rc ep call entry machine valid obs fp src
  have raw := valid.choose_spec
  have outside := outer_boundary raw machine.2 machine.1
  obtain ⟨c,⟨called,push,sp,word,marks⟩,ran,stateC,ip,value,agC⟩ :=
    Compute.Tag.choice_call_exact raw compared.toState outside 0x1ef3 0x17178
      (by decide) (by decide +kernel) (by decide +kernel) compared.rip
  have resume : PublicAt v 312 0x101ef8 := choiceRows (w := .publicKey) rfl v rc ep call machine valid fp src
    (depth := 344) (pc := 0x101ef3) (StackPush.register rfl rfl rfl)
    (fun a ha hp => call_stack_avoids raw a ha (.inr hp)) (by decide) (by decide) (by decide)
    base path compared.rip compared.rsp push sp word marks ran ip stateC.rsp
  have bound := ((arguments_iff input).mp raw.argumentsValid).2.2
  have good : b.regValue .rdi = 1 := by simpa only [ite_eq_left bound] using compared.valid
  have status : (Operand.reg 0 : Operand 8).read c = 1 := by
    change (c.regValue .rax).setWidth 8 = _
    rw [value]
    change (((b.regValue .rdi).setWidth 8).setWidth 64).setWidth 8 = _
    rw [good]
    rfl
  obtain ⟨d,checked,ready,ipD,agD⟩ := Compute.Tag.range_branch
    (readyToStep stateC.machine stateC.bindingsSupported) stateC.loaded ip status outside
  have key : (operation .publicKey).2.image ≠ .aesGcm := by decide
  have set : PublicAt v 313 0x101efa := resume.step key v rc ep call machine valid fp src
    (action := .write (fun _ => True)) (by check_register_row) (fun _ _ => trivial)
  have runD := (path.trans ran).trans checked
  have done : PublicAt v 314 0x101f00 := set.guardTo key v rc ep call machine valid fp src
    (op := .branch (.conditional 5) 6 0x18f) (GuardOp.register rfl ⟨by decide,by decide⟩ rfl rfl) ⟨d,runD,ipD⟩
  have stateD := stateC.after_effect raw checked ready agD (by simp [WritesWithin,Component.Covers])
    ((agD.read (n:=64) (r:=4) (by simp)).trans stateC.rsp) (by simp) (by simp)
  exact ⟨b,d,compared,runD,stateD,ipD,agC.trans agD,done⟩

end ProvableZdr.Gate.CryptoBridge.P256Body
