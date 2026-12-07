import P256.Proofs.Ecdh.Normalize.Invert.Call
import P256.Proofs.Ecdh.Normalize.Finish.Output.Call
import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.Unary
import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.NormalizeOutput

namespace ProvableZdr.Gate.CryptoBridge.P256Body
open Proof Proof.Crypto Prelude Spec Spec.Gate X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open P256.Spec P256.Spec.Program P256.Spec.Program.Routines P256.Proofs P256.Proofs.Program P256.Proofs.Field
open Ecdh.Normalize
attribute [local instance] bodyBindings

abbrev EcdhInverseRows : Prop :=
  ∀ z : Nat, NestedRows 0x114090 40 880 (fun a => [registerRegion a .rsi 32])
    (fun a b => CalleePre a b 0x114090 32 40 880 ∧ MontgomeryAt a (a.regValue .rsi) z)
    (fun a u => InverseValue z u (a.regValue .rdi))

abbrev EcdhFromMontgomeryRows : Prop :=
  ∀ x : Nat, NestedRows 0x107d00 32 40 (fun a => [registerRegion a .rsi 32])
    (fun a b => CalleePre a b 0x107d00 32 32 40 ∧ MontgomeryAt a (a.regValue .rsi) x)
    (fun a u => SecretKeyFromBytes.Scalar.Nat256At u (a.regValue .rdi) x)

private theorem inverseArguments (live : StatusFlag → Prop) : RegisterEffect.Sequence table 3 0x100340 live 0x100350 live := by
  apply RegisterEffect.Sequence.cons (target := 0x100348) (after := live) (action := .keep) (by check_register_row) (fun _ h => h)
  apply RegisterEffect.Sequence.cons (target := 0x10034d) (after := live) (action := .keep) (by check_register_row) (fun _ h => h)
  apply RegisterEffect.Sequence.cons (target := 0x100350) (after := live) (action := .keep) (by check_register_row) (fun _ h => h)
  exact .stop

section
variable {h e ret outer initial args f g n m}
variable (v : EntryView e.after initial) (rc : Reached installed h e.before) (ep : Endpoint installed h e.before outer)
  (call : CryptoCall .p256 e ret) (machine : MachineReady initial) (valid : ecdhOp.valid initial args)
  (fp : Footprint v .p256) (cursor : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)

include v rc ep call machine valid fp cursor in
/-- Invert the projective z-coordinate and retain the returned nonzero flag. -/
theorem ecdh_invert_z {before tick s t live point} (inverseRows : EcdhInverseRows)
    (enter : Advances (returnBoundary initial) before initial s) (past : before ≤ tick)
    (base : EcdhAt v tick 0x100340 live) (path : Advances (returnBoundary initial) tick initial t)
    (pre : Ecdh.Pre s (returnBoundary initial)) (start : stackPtr s = stackPtr initial-512)
    (state : Ecdh.Multiplied s t point) (executed : ∃ fuel, Advances (returnBoundary initial) fuel s t) :
    ∃ k u, Advances (returnBoundary initial) k t u ∧ EcdhAt v (tick+k) 0x100355 (fun _ => False) ∧
      Inverted s u (returnBoundary initial) point := by
  have key : (operation .ecdh).2.image ≠ .aesGcm := by decide
  have atCall := (inverseArguments live).run key v rc ep call machine valid fp cursor base
  apply invert_with (atReturn := fun j _ => EcdhAt v (tick+j) 0x100355 (fun _ => False)) pre.toCalleePre state executed
  intro a three frame rip src dst value
  obtain ⟨k,u,run,atU,finished,pc,val,saved,bytes,_⟩ := ecdh_unary (resultAt := InverseValue point.z) (inverseRows point.z)
    v rc ep call machine valid fp cursor enter (by omega) (path.trans three) pre start frame inverseLayout rfl
    (by decide) 0x350 0x13d3b (by decide) (by decide +kernel) (by decide) (by decide)
    (inProgram_of_textOffset 0x14090 (by decide)) (StackPush.register rfl rfl rfl) atCall rip src dst value
  change EcdhAt v (tick+3+k) 0x100355 (fun _ => False) at atU
  exact ⟨k,u,run,by simpa only [Nat.add_assoc] using atU,finished,pc,val,saved,
    bytes 1904 96 (by decide) (by decide) (Or.inl (by decide))⟩

include v rc ep call machine valid fp cursor in
/-- Convert the selected x-coordinate from Montgomery form and serialize it through the nested RET. -/
theorem ecdh_convert_return {before tick s t x live} (provider : EcdhFromMontgomeryRows)
    (enter : Advances (returnBoundary initial) before initial s) (past : before ≤ tick)
    (base : EcdhAt v tick 0x10052a live) (path : Advances (returnBoundary initial) tick initial t)
    (pre : Ecdh.Pre s (returnBoundary initial)) (start : stackPtr s = stackPtr initial-512)
    (out : s.regValue .rdi = stackPtr initial-504) (state : Finish.Output.Prepared s t (returnBoundary initial) x) :
    ∃ k u, Advances (returnBoundary initial) k t u ∧ CalleeResult s u (returnBoundary initial) 32 3464 ∧
      (registerRegion s .rdi 32).HasBytes u.external (Standards.SECG.ECC.Encoding.natToOctets 32 x) ∧
      EcdhAt v (tick+k) (returnBoundary s).rip (fun _ => False) := by
  obtain ⟨k,a,run,atA,frame,pc,value,saved,_,_⟩ := ecdh_unary
    (resultAt := fun u addr => SecretKeyFromBytes.Scalar.Nat256At u addr x) (provider x)
    v rc ep call machine valid fp cursor enter past path pre start state.toFrameState Finish.Output.conversionLayout
    rfl (by decide) 0x52a 0x77d1 (by decide) (by decide +kernel) (by decide) (by decide)
    (inProgram_of_textOffset 0x7d00 (by decide)) (StackPush.register rfl rfl rfl) base state.rip state.rsi state.rdi state.x
  obtain ⟨j,toT⟩ := state.execution
  obtain ⟨u,tail,result,bytes,after⟩ := ecdh_normalize_output v rc ep call machine valid fp cursor atA (path.trans run)
    pre start out frame pc ((saved .rbx (by simp)).trans state.output) value ⟨j+k,toT.trans run⟩
  exact ⟨k+21,u,run.trans tail,result,bytes,by simpa only [Nat.add_assoc] using after⟩

end
end ProvableZdr.Gate.CryptoBridge.P256Body
