import ProvableZdr.Gate.CryptoBridge.Walk.P256Sec1.Guards
import ProvableZdr.Gate.CryptoBridge.Walk.GuardSequence

namespace ProvableZdr.Gate.CryptoBridge.P256Body
open Proof Proof.Crypto Spec Spec.Gate X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open Prelude P256.Proofs.Program
attribute [local instance] bodyBindings

section
variable {h e ret state initial input f g n m}
variable (v : EntryView e.after initial) (rc : Reached installed h e.before)
  (ep : Endpoint installed h e.before state) (call : CryptoCall .p256 e ret)
  (machine : MachineReady initial) (valid : sec1Op.valid initial input) (fp : Footprint v .p256)
  (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)

include v rc ep call machine valid fp src in
/-- Compute the stack-buffer addresses and padding count before the call to
memset. The unsigned conditional move uses the flags of the length comparison. -/
theorem Sec1.decoderSetup {tick} (base : Sec1At v tick 0x10e522) :
    Sec1At v (tick+12) 0x10e54c := by
  have key : (operation .sec1).2.image ≠ .aesGcm := by decide
  have p1 : Sec1At v (tick+1) 0x10e525 := base.step key v rc ep call machine valid fp src
    (action := .keep) (by check_register_row) (fun _ h => h)
  have p2 : Sec1At v (tick+2) 0x10e52a := p1.step key v rc ep call machine valid fp src
    (action := .keep) (by check_register_row) (fun _ h => h)
  have p3 : Sec1At v (tick+3) 0x10e52d := p2.step key v rc ep call machine valid fp src
    (action := .write (fun _ => True)) (by check_register_row) (fun _ _ => trivial)
  have p4 : Sec1At v (tick+4) 0x10e530 := p3.step key v rc ep call machine valid fp src
    (action := .write GuardOp.live) (by check_register_row) (fun _ h => h)
  have p5 : Sec1At v (tick+5) 0x10e534 := p4.step key v rc ep call machine valid fp src
    (action := .write (fun _ => True)) (by check_register_row) (fun _ _ => trivial)
  have p6 : Sec1At v (tick+6) 0x10e539 := p5.step key v rc ep call machine valid fp src
    (action := .keep) (by check_register_row) (fun _ h => h)
  have p7 : Sec1At v (tick+7) 0x10e53d := p6.guard key v rc ep call machine valid fp src
    (op := .cmov64 2 0 1) (GuardOp.register rfl (by unfold GuardOp.CheckedOperands; decide) rfl rfl) (fun _ => rfl)
  have p8 : Sec1At v (tick+8) 0x10e541 := p7.step key v rc ep call machine valid fp src
    (action := .keep) (by check_register_row) (fun _ h => h)
  have p9 : Sec1At v (tick+9) 0x10e544 := p8.step key v rc ep call machine valid fp src
    (action := .keep) (by check_register_row) (fun _ h => h)
  have p10 : Sec1At v (tick+10) 0x10e546 := p9.step key v rc ep call machine valid fp src
    (action := .write GuardOp.live) (by check_register_row) (fun _ h => h)
  have p11 : Sec1At v (tick+11) 0x10e549 := p10.step key v rc ep call machine valid fp src
    (action := .keep) (by check_register_row) (fun _ h => h)
  have p12 : Sec1At v (tick+12) 0x10e54c := p11.step key v rc ep call machine valid fp src
    (action := .keep) (by check_register_row) (fun _ h => h)
  exact p12

include v rc ep call machine valid fp src in
/-- Restore the destination, source and byte count for the input copy.
No status flags are required from the completed memset call. -/
theorem Sec1.decoderCopySetup {tick live} (base : Sec1At v tick 0x10e552 live) :
    Sec1At v (tick+3) 0x10e55b live := by
  have key : (operation .sec1).2.image ≠ .aesGcm := by decide
  have p1 : Sec1At v (tick+1) 0x10e555 live := base.step key v rc ep call machine valid fp src
    (action := .keep) (by check_register_row) (fun _ h => h)
  have p2 : Sec1At v (tick+2) 0x10e558 live := p1.step key v rc ep call machine valid fp src
    (action := .keep) (by check_register_row) (fun _ h => h)
  exact p2.step key v rc ep call machine valid fp src (action := .keep) (by check_register_row) (fun _ h => h)

end
end ProvableZdr.Gate.CryptoBridge.P256Body
