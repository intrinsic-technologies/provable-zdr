import P256.Proofs.EcdhWrapper.Finish.Return.Control
import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.Output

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
/-- Take the successful status branch, then check the capacity for the length header. -/
theorem ecdh_return_control {tick s live} (base : EcdhAt v tick 0x106cab live)
    (path : Advances (returnBoundary initial) tick initial s) (ready : ReadyToStep s)
    (loaded : ProgramLoaded s) (rip : s.RIP = 0x106cab) (cap : 7 < (s.regValue .r8).toNat) :
    EcdhAt v (tick+6) 0x106cd5 := by
  have key : (operation .ecdh).2.image ≠ .aesGcm := by decide
  obtain ⟨⟨a,four,ipA⟩,t,six,_,ipT,_⟩ := Finish.Return.control_exact
    (outer_boundary valid.choose_spec machine.2 machine.1) ready loaded rip cap
  have p1 : EcdhAt v (tick+1) 0x106cad := base.step key v rc ep call machine valid fp src
    (action := .write GuardOp.live) (by check_register_row) (fun _ h => h)
  have p2 : EcdhAt v (tick+2) 0x106cb2 := p1.step key v rc ep call machine valid fp src
    (action := .keep) (by check_register_row) (fun _ h => h)
  have p3 : EcdhAt v (tick+3) 0x106cb5 := p2.step key v rc ep call machine valid fp src
    (action := .write (fun _ => True)) (by check_register_row) (fun _ _ => trivial)
  have p4 : EcdhAt v (tick+4) 0x106ccf := p3.guardTo key v rc ep call machine valid fp src
    (op := .branch (.conditional 5) 2 0x18) (GuardOp.register rfl ⟨by decide,by decide⟩ rfl rfl)
    ⟨a,path.trans four,ipA⟩
  have p5 : EcdhAt v (tick+5) 0x106cd3 := p4.guard key v rc ep call machine valid fp src
    (op := .cmpImm 8 7) (GuardOp.register rfl (by trivial) rfl rfl) (fun _ => rfl)
  exact p5.guardTo key v rc ep call machine valid fp src (op := .branch (.conditional 6) 2 0x37)
    (GuardOp.register rfl ⟨by decide,by decide⟩ rfl rfl) ⟨t,path.trans six,ipT⟩

include v rc ep call machine valid fp src in
/-- Store the length header and produce successful status in EAX. -/
theorem ecdh_return_header {tick s live} (base : EcdhAt v tick 0x106cd5 live)
    (path : Advances (returnBoundary initial) tick initial s)
    (out : s.regValue .rcx = initial.regValue .rcx) : EcdhAt v (tick+3) 0x106cdc := by
  have key : (operation .ecdh).2.image ≠ .aesGcm := by decide
  have saved := ecdh_output_word v rc ep call machine valid fp src
    ⟨0x106cd5,3,.base 1 .none,64,.move (.reg 0)⟩ (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ (by decide) rfl)
    rfl rfl base (off := 0) (by decide) (fun {r p k} here => by
      have h := (show _root_.Crypto.RawPrefix (returnBoundary initial) initial tick
        (fun r => r.regValue .rcx = initial.regValue .rcx) from ⟨s,path,out⟩).atState here.rawAdvances.1
      exact congrArg (· + 0) h)
  have p2 : EcdhAt v (tick+2) 0x106cda := saved.step key v rc ep call machine valid fp src
    (action := .write GuardOp.live) (by check_register_row) (fun _ h => h)
  exact p2.step key v rc ep call machine valid fp src (action := .keep) (by check_register_row) (fun _ h => h)

end
end ProvableZdr.Gate.CryptoBridge.P256Body
