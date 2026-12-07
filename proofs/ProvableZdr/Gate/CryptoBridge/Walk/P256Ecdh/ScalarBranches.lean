import P256.Proofs.EcdhWrapper.Scalar.Validity
import P256.Proofs.EcdhWrapper.Nonzero.Arguments
import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.Choice

namespace ProvableZdr.Gate.CryptoBridge.P256Body
open Proof Proof.Crypto Prelude Spec Spec.Gate X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open P256.Spec.Program.Routines P256.Proofs.Program P256.Proofs.EcdhWrapper
attribute [local instance] bodyBindings

section
variable {h e ret state initial args f g n m}
variable (v : EntryView e.after initial) (rc : Reached installed h e.before)
  (ep : Endpoint installed h e.before state) (call : CryptoCall .p256 e ret)
  (machine : MachineReady initial) (valid : ecdhOp.valid initial args) (fp : Footprint v .p256)
  (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)

include v rc ep call machine valid fp src in
/-- Invert the comparison's zero result and return a one-byte Choice to the scalar-save block. -/
theorem ecdh_invert_choice {tick s live} (base : EcdhAt v tick 0x106917 live)
    (path : Advances (returnBoundary initial) tick initial s) (ready : ReadyToStep s) (loaded : ProgramLoaded s)
    (grow : ∀ a : BitVec 64, (initial.external[a]?).isSome → (s.external[a]?).isSome)
    (rip : s.RIP = 0x106917) (stack : stackPtr s = stackPtr initial-504) (al : (s.regValue .rax).setWidth 8 = 0) :
    ∃ t, Advances (returnBoundary initial) 9 s t ∧ ReadyToStep t ∧ t.RIP = 0x106923 ∧ stackPtr t = stackPtr initial-504 ∧ t.regValue .rax = 1 ∧
      AgreesExcept (Nonzero.clobbers initial) s t ∧ EcdhAt v (tick+9) 0x106923 := by
  have key : (operation .ecdh).2.image ≠ .aesGcm := by decide
  have a1 : EcdhAt v (tick+1) 0x106919 live := base.step key v rc ep call machine valid fp src
    (action := .keep) (by check_register_row) (fun _ h => h)
  have a2 : EcdhAt v (tick+2) 0x10691b GuardOp.live := a1.step key v rc ep call machine valid fp src
    (action := .write GuardOp.live) (by check_register_row) (fun _ h => h)
  have a3 : EcdhAt v (tick+3) 0x10691e GuardOp.live := a2.step key v rc ep call machine valid fp src
    (action := .keep) (by check_register_row) (fun _ h => h)
  obtain ⟨d,three,rd,ip,di,ag⟩ := Nonzero.invert (outer_boundary valid.choose_spec machine.2 machine.1)
    ready loaded rip al
  have st : stackPtr d = stackPtr initial-504 := (ag.read (n := 64) (r := 4) (by simp)).trans stack
  obtain ⟨t,six,rt,it,back,out,frame,rows⟩ := ecdh_choice_at_depth v rc ep call machine valid fp src
    504 (by decide) (by decide) 0x691e 0x1274d (by decide) (by decide +kernel) (by decide) (StackPush.register rfl rfl rfl)
    a3 (path.trans three) rd (Nonzero.loaded_after valid.choose_spec (ag.mono (by simp [Nonzero.clobbers])) loaded)
    (fun a ha => ag.grow a (grow a ha)) st ip
  refine ⟨t,three.trans six,rt,it,back.trans st,?_,(ag.trans frame).mono (by simp [Nonzero.clobbers]),rows⟩
  change t.regValue .rax = ((d.regValue .rdi).setWidth 8).setWidth 64 at out
  rw [out,di]
  rfl

include v rc ep call machine valid fp src in
/-- A one-byte Choice containing both validity bits returns before the final accepted branch. -/
theorem ecdh_scalar_valid_branch {tick s live} (base : EcdhAt v tick 0x106969 live)
    (path : Advances (returnBoundary initial) tick initial s) (ready : ReadyToStep s) (loaded : ProgramLoaded s)
    (grow : ∀ a : BitVec 64, (initial.external[a]?).isSome → (s.external[a]?).isSome)
    (rip : s.RIP = 0x106969) (stack : stackPtr s=stackPtr initial-504) (arg : s.regValue .rdi = 1) :
    ∃ t, Advances (returnBoundary initial) 8 s t ∧ ReadyToStep t ∧ t.RIP = 0x106976 ∧ stackPtr t = stackPtr s ∧
      AgreesExcept (Nonzero.clobbers initial) s t ∧ EcdhAt v (tick+8) 0x106976 := by
  have key : (operation .ecdh).2.image ≠ .aesGcm := by decide
  obtain ⟨u,six,ru,iu,back,al,ag,atSix⟩ := ecdh_choice_at_depth v rc ep call machine valid fp src
    504 (by decide) (by decide) 0x6969 0x12702 (by decide) (by decide +kernel) (by decide) (StackPush.register rfl rfl rfl)
    base path ready loaded grow stack rip
  change u.regValue .rax = ((s.regValue .rdi).setWidth 8).setWidth 64 at al
  have one : (u.regValue .rax).setWidth 8 = 1 := by rw [al,arg]; rfl
  obtain ⟨t,two,rt,it,gt⟩ := Scalar.validity_branch (outer_boundary valid.choose_spec machine.2 machine.1)
    ru (Nonzero.loaded_after valid.choose_spec (ag.mono (by simp [Nonzero.clobbers])) loaded) iu one
  have a7 : EcdhAt v (tick+7) 0x106970 := atSix.step key v rc ep call machine valid fp src
    (action := .write (fun _ => True)) (by check_register_row) (fun _ _ => trivial)
  exact ⟨t,six.trans two,rt,it,(gt.read (n := 64) (r := 4) (by simp)).trans back,(ag.trans gt).mono (by simp [Nonzero.clobbers]),
    a7.guardTo key v rc ep call machine valid fp src (op := .branch (.conditional 5) 6 0x378)
      (GuardOp.register rfl ⟨by decide,by decide⟩ rfl rfl) ⟨t,path.trans (six.trans two),it⟩⟩

end
end ProvableZdr.Gate.CryptoBridge.P256Body
