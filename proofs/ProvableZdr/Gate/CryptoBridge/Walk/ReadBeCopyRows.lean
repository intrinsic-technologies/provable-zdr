import ProvableZdr.Gate.CryptoBridge.Walk.ReadBeLimb

namespace ProvableZdr.Gate.CryptoBridge.P256Body
open Proof Proof.Crypto Spec Spec.Gate X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
attribute [local instance] bodyBindings

abbrev copyDeadFlags : StatusFlag → Prop := fun _ => False

theorem copyHeadRowsFrom (incoming : StatusFlag → Prop) :
    RegisterEffect.Sequence table 5 0x11c930 incoming 0x11c940 GuardOp.live := by
  apply RegisterEffect.Sequence.cons (target := 0x11c933) (after := incoming) (action := .keep)
    (by check_register_row) (fun _ h => h)
  apply RegisterEffect.Sequence.cons (target := 0x11c936) (after := incoming) (action := .keep)
    (by check_register_row) (fun _ h => h)
  apply RegisterEffect.Sequence.cons (target := 0x11c939) (after := copyDeadFlags) (action := .write copyDeadFlags)
    (by check_register_row) (fun _ h => h)
  apply RegisterEffect.Sequence.cons (target := 0x11c93d) (after := copyDeadFlags) (action := .write copyDeadFlags)
    (by check_register_row) (fun _ h => h)
  exact .cons (action := .write (fun _ => True)) (by check_register_row) (fun _ _ => trivial) .stop

theorem copyHeadRows :
    RegisterEffect.Sequence table 5 0x11c930 GuardOp.live 0x11c940 GuardOp.live :=
  copyHeadRowsFrom _

theorem copyWordRows :
    RegisterEffect.Sequence table 3 0x11c949 GuardOp.live 0x11c953 copyDeadFlags := by
  apply RegisterEffect.Sequence.cons (target := 0x11c94c) (after := copyDeadFlags) (action := .write copyDeadFlags)
    (by check_register_row) (fun _ h => h)
  apply RegisterEffect.Sequence.cons (target := 0x11c94f) (after := copyDeadFlags) (action := .keep)
    (by check_register_row) (fun _ h => h)
  exact .cons (action := .write copyDeadFlags) (by check_register_row) (fun _ h => h) .stop

theorem copyTailRows :
    RegisterEffect.Sequence table 2 0x11c956 copyDeadFlags 0x11c95c GuardOp.live := by
  apply RegisterEffect.Sequence.cons (target := 0x11c959) (after := GuardOp.live) (action := .write GuardOp.live)
    _ (fun _ h => h)
  · exact .cons (action := .keep) (by check_register_row) (fun _ h => h) .stop
  · apply RegisterEffect.register rfl rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) _ (fun _ => rfl) rfl
    intro r
    refine ⟨_, rfl, ?_⟩
    intro f hf
    cases f <;> first | rfl | exact (hf rfl).elim

/-- Set the alignment count and select it with the carry from the preceding CMP. -/
theorem copyHeadPrefix {h e ret state initial input tick f g n m}
    (v : EntryView e.after initial) (rc : Reached installed h e.before)
    (ep : Endpoint installed h e.before state) (call : CryptoCall .p256 e ret)
    (machine : MachineReady initial) (valid : secretOp.valid initial input) (fp : Footprint v .p256)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (base : SecretAt v tick 0x11c930) : SecretAt v (tick+7) 0x11c947 := by
  have key : (operation .secretKey).2.image ≠ .aesGcm := by decide
  have first := RegisterEffect.Sequence.run key v rc ep call machine valid fp src copyHeadRows base
  have selected : SecretAt v (tick+6) 0x11c944 := first.guard key v rc ep call machine valid fp src
    (op := .cmov64 2 8 2) (GuardOp.register rfl (by unfold GuardOp.CheckedOperands; decide) rfl rfl) (fun _ => rfl)
  exact selected.step key v rc ep call machine valid fp src (action := .keep) (by check_register_row) (fun _ h => h)

end ProvableZdr.Gate.CryptoBridge.P256Body
