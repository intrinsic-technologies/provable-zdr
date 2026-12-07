import ProvableZdr.Gate.CryptoBridge.Walk.P256At
import ProvableZdr.Gate.CryptoBridge.Walk.NestedSaves
import P256.Proofs.Field.Square.Entry

namespace ProvableZdr.Gate.CryptoBridge.P256Body
open Proof Proof.Crypto Spec Spec.Gate Prelude X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open P256.Proofs.Program P256.Proofs.Field P256.Proofs.Field.Montgomery
attribute [local instance] bodyBindings

private theorem squareRegisters : RegisterEffect.Sequence table 6 0x113801 (fun _ => False) 0x11381e (fun _ => False) := by
  apply RegisterEffect.Sequence.cons (target := 0x113808) (after := fun _ => False)
    (action := .write (fun _ => False)) (by check_register_row) (fun _ hf => hf)
  apply RegisterEffect.Sequence.cons (target := 0x11380b) (after := fun _ => False)
    (action := .keep) (by check_register_row) (fun _ hf => hf)
  apply RegisterEffect.Sequence.cons (target := 0x113810) (after := fun _ => False)
    (action := .keep) (by check_register_row) (fun _ hf => hf)
  apply RegisterEffect.Sequence.cons (target := 0x113815) (after := fun _ => False)
    (action := .keep) (by check_register_row) (fun _ hf => hf)
  apply RegisterEffect.Sequence.cons (target := 0x11381b) (after := fun _ => False)
    (action := .keep) (by check_register_row) (fun _ hf => hf)
  exact .cons (action := .keep) (by check_register_row) (fun _ hf => hf) .stop

theorem fieldSquareEntry {w : Wrapper} (image : (operation w).2.image = .p256) {args : (operation w).1}
    {h e ret state initial f g n m tick s}
    (v : EntryView e.after initial) (rc : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall (operation w).2.image e ret) (machine : MachineReady initial)
    (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (entered : Advances (returnBoundary initial) tick initial s)
    (pre : CalleePre s (returnBoundary initial) 0x113800 32 32 280)
    (stack : ∀ a, (Stack.region s 280).Contains a → p256Owned w e a)
    (base : P256At image v tick 0x113800 (fun _ => False)) :
    ∃ t, Advances (returnBoundary initial) 8 s t ∧ SchoolbookEntry s t (returnBoundary initial) .rsi 0x113823 ∧
      P256At image v (tick+8) 0x11c960 (fun _ => False) := by
  let key := p256Key image
  obtain ⟨b,t,seven,sp,eight,entry⟩ := Square.schoolbook_entry_correct_exact pre
  have pages := fun a ha page => pre.avoids (Stack.region s 280) (by simp) a ha (.inr page)
  have saved := StackPush.pushWithin key v rc ep call machine valid fp src entered pre.stack pages stack base (depth := 0)
    (fun here => by cases Option.some.inj (here.rawAdvances.1.symm.trans entered); simp)
    (forWrapper image (fun tbl => StackPush.Registered tbl 0x113800 0x113801 (.reg 3)) (StackPush.register rfl rfl rfl))
    (Nat.le_refl _) (by decide) (by decide)
  have argsReady := RegisterEffect.Sequence.run key v rc ep call machine valid fp src
    (forWrapper image (fun tbl => RegisterEffect.Sequence tbl 6 0x113801 (fun _ => False) 0x11381e (fun _ => False))
      squareRegisters) saved.1
  have pushed := StackPush.pushWithin key v rc ep call machine valid fp src entered pre.stack pages stack argsReady (depth := 136)
    (fun here => by cases Option.some.inj (here.rawAdvances.1.symm.trans (entered.trans seven)); exact sp)
    (forWrapper image (fun tbl => StackPush.Registered tbl 0x11381e 0x11c960 (.imm 0x113823)) (StackPush.register rfl rfl rfl))
    (by omega) (by decide) (by decide)
  exact ⟨t,eight,entry,pushed.1⟩

end ProvableZdr.Gate.CryptoBridge.P256Body
