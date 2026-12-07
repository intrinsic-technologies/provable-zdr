import P256.Proofs.Ecdh.Initial.Select
import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.FieldSelect

namespace ProvableZdr.Gate.CryptoBridge.P256Body
open Proof Proof.Crypto Prelude Spec Spec.Gate X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open P256.Spec P256.Spec.Program P256.Spec.Program.Routines P256.Proofs P256.Proofs.Program
open P256.Proofs.Ecdh.Initial
attribute [local instance] bodyBindings

private theorem firstRows (live : StatusFlag → Prop) : RegisterEffect.Sequence table 6 0x1000e6 live 0x100101 live := by
  apply RegisterEffect.Sequence.cons (target := 0x1000e9) (after := live) (action := .keep) (by check_register_row) (fun _ h => h)
  apply RegisterEffect.Sequence.cons (target := 0x1000f1) (after := live) (action := .keep) (by check_register_row) (fun _ h => h)
  apply RegisterEffect.Sequence.cons (target := 0x1000f9) (after := live) (action := .keep) (by check_register_row) (fun _ h => h)
  apply RegisterEffect.Sequence.cons (target := 0x1000fc) (after := live) (action := .keep) (by check_register_row) (fun _ h => h)
  apply RegisterEffect.Sequence.cons (target := 0x1000ff) (after := live) (action := .keep) (by check_register_row) (fun _ h => h)
  apply RegisterEffect.Sequence.cons (target := 0x100101) (after := live) (action := .keep) (by check_register_row) (fun _ h => h)
  exact .stop

private theorem secondRows (live : StatusFlag → Prop) : RegisterEffect.Sequence table 4 0x100106 live 0x10011b live := by
  apply RegisterEffect.Sequence.cons (target := 0x10010e) (after := live) (action := .keep) (by check_register_row) (fun _ h => h)
  apply RegisterEffect.Sequence.cons (target := 0x100116) (after := live) (action := .keep) (by check_register_row) (fun _ h => h)
  apply RegisterEffect.Sequence.cons (target := 0x100119) (after := live) (action := .keep) (by check_register_row) (fun _ h => h)
  apply RegisterEffect.Sequence.cons (target := 0x10011b) (after := live) (action := .keep) (by check_register_row) (fun _ h => h)
  exact .stop

private theorem thirdRows (live : StatusFlag → Prop) : RegisterEffect.Sequence table 4 0x100120 live 0x100135 live := by
  apply RegisterEffect.Sequence.cons (target := 0x100128) (after := live) (action := .keep) (by check_register_row) (fun _ h => h)
  apply RegisterEffect.Sequence.cons (target := 0x100130) (after := live) (action := .keep) (by check_register_row) (fun _ h => h)
  apply RegisterEffect.Sequence.cons (target := 0x100133) (after := live) (action := .keep) (by check_register_row) (fun _ h => h)
  apply RegisterEffect.Sequence.cons (target := 0x100135) (after := live) (action := .keep) (by check_register_row) (fun _ h => h)
  exact .stop

/-- Execute the three field selections that convert a decoded affine point to a projective point. -/
theorem ecdh_select_coordinates {h e ret outer initial args f g n m before tick s t point live}
    (provider : EcdhFieldSelectRows) (v : EntryView e.after initial) (rc : Reached installed h e.before)
    (ep : Endpoint installed h e.before outer) (call : CryptoCall .p256 e ret) (machine : MachineReady initial)
    (valid : ecdhOp.valid initial args) (fp : Footprint v .p256)
    (cursor : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (base : EcdhAt v tick 0x1000e6 live) (path : Advances (returnBoundary initial) tick initial t)
    (enter : Advances (returnBoundary initial) before initial s) (past : before ≤ tick)
    (pre : Ecdh.Pre s (returnBoundary initial)) (start : stackPtr s = stackPtr initial-512)
    (copied : Copied s t point) :
    ∃ k u, Advances (returnBoundary initial) k t u ∧ Selected s u point ∧ EcdhAt v (tick+k) 0x10013a (fun _ => False) := by
  have key : (operation .ecdh).2.image ≠ .aesGcm := by decide
  let atStep := fun (j : Nat) (u : RamState) => Advances (returnBoundary initial) (tick+j) initial u ∧
    EcdhAt v (tick+j) u.RIP (fun _ => False)
  have hooks : SelectSteps s (returnBoundary initial) atStep := by
    refine ⟨?_,?_,?_,?_⟩
    · intro j a u old rip run effect
      obtain ⟨toA,atA⟩ := old
      rw [rip] at atA
      have next := (firstRows (fun _ => False)).run key v rc ep call machine valid fp cursor atA
      refine ⟨by simpa only [Nat.add_assoc] using toA.trans run,?_⟩
      change EcdhAt v ((tick+j)+6) 0x100101 (fun _ => False) at next
      simpa only [effect.rip,firstEffect,Nat.add_assoc] using next
    · intro j a u old rip run effect
      obtain ⟨toA,atA⟩ := old
      rw [rip] at atA
      have next := (secondRows (fun _ => False)).run key v rc ep call machine valid fp cursor atA
      refine ⟨by simpa only [Nat.add_assoc] using toA.trans run,?_⟩
      change EcdhAt v ((tick+j)+4) 0x10011b (fun _ => False) at next
      simpa only [effect.rip,secondEffect,Nat.add_assoc] using next
    · intro j a u old rip run effect
      obtain ⟨toA,atA⟩ := old
      rw [rip] at atA
      have next := (thirdRows (fun _ => False)).run key v rc ep call machine valid fp cursor atA
      refine ⟨by simpa only [Nat.add_assoc] using toA.trans run,?_⟩
      change EcdhAt v ((tick+j)+4) 0x100135 (fun _ => False) at next
      simpa only [effect.rip,thirdEffect,Nat.add_assoc] using next
    · intro j a x y choice old frame site known rip src right out hx hy bit
      obtain ⟨toA,atA⟩ := old
      rw [rip] at atA
      have row : StackPush.Registered table (Extracted.textAddress+BitVec.ofNat 64 site.codeOffset) 0x114380
          (.imm (Extracted.textAddress+BitVec.ofNat 64 site.codeOffset+5)) := by
        rcases known with rfl | rfl | rfl <;> exact StackPush.register rfl rfl rfl
      obtain ⟨n,u,run,result,after⟩ := ecdh_field_select provider v rc ep call machine valid fp cursor site row atA
        toA enter (by omega) pre frame start rip src right out hx hy bit
      refine ⟨1+n,u,run,result,by simpa only [Nat.add_assoc] using toA.trans run,?_⟩
      simpa only [result.rip,Nat.add_assoc] using after
  have origin : atStep 0 t := ⟨path,by simpa only [copied.rip,Nat.add_zero] using nestedEntry base⟩
  obtain ⟨k,u,run,selected,_,atU⟩ := select_tracked pre copied hooks origin
  exact ⟨k,u,run,selected,selected.rip ▸ atU⟩

end ProvableZdr.Gate.CryptoBridge.P256Body
