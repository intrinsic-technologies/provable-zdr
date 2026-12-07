import P256.Proofs.Ecdh.Prepare
import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.PrepareCalls
import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.TableRows
import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.InitialPoint
import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.Multiply

namespace ProvableZdr.Gate.CryptoBridge.P256Body
open Proof Proof.Crypto Prelude Spec Spec.Gate X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open P256.Spec P256.Spec.Program P256.Spec.Program.Routines P256.Proofs P256.Proofs.Program
attribute [local instance] bodyBindings

private theorem copyArguments (live : StatusFlag → Prop) : RegisterEffect.Sequence table 4 0x100304 live 0x10031c live := by
  apply RegisterEffect.Sequence.cons (target := 0x10030c) (after := live) (action := .keep) (by check_register_row) (fun _ h => h)
  apply RegisterEffect.Sequence.cons (target := 0x100311) (after := live) (action := .keep) (by check_register_row) (fun _ h => h)
  apply RegisterEffect.Sequence.cons (target := 0x100314) (after := live) (action := .keep) (by check_register_row) (fun _ h => h)
  apply RegisterEffect.Sequence.cons (target := 0x10031c) (after := live) (action := .keep) (by check_register_row) (fun _ h => h)
  exact .stop

private theorem loopArguments (live : StatusFlag → Prop) : RegisterEffect.Sequence table 5 0x100322 live 0x10033b live := by
  apply RegisterEffect.Sequence.cons (target := 0x10032a) (after := live) (action := .keep) (by check_register_row) (fun _ h => h)
  apply RegisterEffect.Sequence.cons (target := 0x10032f) (after := live) (action := .keep) (by check_register_row) (fun _ h => h)
  apply RegisterEffect.Sequence.cons (target := 0x100335) (after := live) (action := .keep) (by check_register_row) (fun _ h => h)
  apply RegisterEffect.Sequence.cons (target := 0x100338) (after := live) (action := .keep) (by check_register_row) (fun _ h => h)
  apply RegisterEffect.Sequence.cons (target := 0x10033b) (after := live) (action := .keep) (by check_register_row) (fun _ h => h)
  exact .stop

section
variable {h e ret outer initial args f g n m}
variable (v : EntryView e.after initial) (rc : Reached installed h e.before) (ep : Endpoint installed h e.before outer)
  (call : CryptoCall .p256 e ret) (machine : MachineReady initial) (valid : ecdhOp.valid initial args)
  (fp : Footprint v .p256) (cursor : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)

include v rc ep call machine valid fp cursor in
private theorem radixArguments {tick a live} (base : EcdhAt v tick 0x1002f2 live)
    (path : Advances (returnBoundary initial) tick initial a) (ip : a.RIP = 0x1002f2)
    (stack : stackPtr a = stackPtr initial-2568) : EcdhAt v (tick+3) 0x1002ff live := by
  have key : (operation .ecdh).2.image ≠ .aesGcm := by decide
  have p0 := ecdh_locate v base path ip (depth := 2568) stack
  have a1 : EcdhAt v (tick+1) 0x1002f7 live := base.step key v rc ep call machine valid fp cursor
    (action := .keep) (by check_register_row) (fun _ h => h)
  have p1 := RegisterEffect.AtPC.withStack cursor p0 a1 ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩
  have a2 : EcdhAt v (tick+2) 0x1002fa live := a1.step key v rc ep call machine valid fp cursor
    (action := .keep) (by check_register_row) (fun _ h => h)
  have p2 := RegisterEffect.AtPC.withStack cursor p1 a2 ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩
  have p3 := RegisterEffect.AtPC.stackLoadAtDepth key v rc ep call machine valid fp cursor
    ⟨0x1002fa,5,.sib 4 none 0 (.d8 8),64,6⟩
    (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) p2 (displacement := 8) (offset := 2560)
    (fun _ => rfl) rfl (by decide) (by decide) (by decide)
  exact ⟨p3.paired,fun here => (p3.position here).1⟩

include v rc ep call machine valid fp cursor in
theorem ecdh_loop_arguments {before tick s t d point live} (radixRows : EcdhRadixRows)
    (base : EcdhAt v tick 0x1002f2 live) (path : Advances (returnBoundary initial) tick initial t)
    (enter : Advances (returnBoundary initial) before initial s) (past : before ≤ tick)
    (pre : Ecdh.Pre s (returnBoundary initial)) (start : stackPtr s = stackPtr initial-512)
    (input : s.regValue .rsi = stackPtr initial-160) (scalar : SecretKeyFromBytes.Scalar.Nat256At s (s.regValue .rsi) d)
    (prepared : Ecdh.Prepared s t point) :
    ∃ k u, Advances (returnBoundary initial) k t u ∧ Ecdh.Ready s u d point ∧ EcdhAt v (tick+k) 0x10033b (fun _ => False) := by
  have key : (operation .ecdh).2.image ≠ .aesGcm := by decide
  let atStep := fun (j : Nat) (a : RamState) => Advances (returnBoundary initial) (tick+j) initial a ∧
    EcdhAt v (tick+j) a.RIP (fun _ => False)
  have hooks : Ecdh.PreparationSteps s (returnBoundary initial) atStep := by
    constructor
    · intro j a u old frame rip run effect
      obtain ⟨toA,atA⟩ := old
      rw [rip] at atA
      have stack : stackPtr a = stackPtr initial-2568 := by rw [frame.rsp,start,BitVec.sub_sub]; rfl
      have next := radixArguments v rc ep call machine valid fp cursor atA toA rip stack
      exact ⟨by simpa only [Nat.add_assoc] using toA.trans run,by simpa only [effect.rip,Ecdh.Prepare.radixArgsEffect,Nat.add_assoc] using next⟩
    · intro j a u old rip run effect
      obtain ⟨toA,atA⟩ := old
      rw [rip] at atA
      have next := (copyArguments _).run key v rc ep call machine valid fp cursor atA
      change EcdhAt v (tick+j+4) 0x10031c (fun _ => False) at next
      exact ⟨by simpa only [Nat.add_assoc] using toA.trans run,by simpa only [effect.rip,Ecdh.Prepare.copyArgsEffect,Nat.add_assoc] using next⟩
    · intro j a u old rip run effect
      obtain ⟨toA,atA⟩ := old
      rw [rip] at atA
      have next := (loopArguments _).run key v rc ep call machine valid fp cursor atA
      change EcdhAt v (tick+j+5) 0x10033b (fun _ => False) at next
      exact ⟨by simpa only [Nat.add_assoc] using toA.trans run,by simpa only [effect.rip,Ecdh.Prepare.multiplyArgsEffect,Nat.add_assoc] using next⟩
    · intro j a x old frame rip src dst value
      obtain ⟨toA,atA⟩ := old
      rw [rip] at atA
      obtain ⟨n,u,run,result,after⟩ := ecdh_radix_call v rc ep call machine valid fp cursor radixRows atA toA enter
        (by omega) pre start input frame rip src dst value
      exact ⟨1+n,u,run,result,by simpa only [Nat.add_assoc] using toA.trans run,by simpa only [result.2.1,Nat.add_assoc] using after⟩
    · intro j a old frame rip src dst count
      obtain ⟨toA,atA⟩ := old
      rw [rip] at atA
      obtain ⟨n,u,run,result,after⟩ := ecdh_table_memcpy v rc ep call machine valid fp cursor atA toA pre start frame rip src dst count
      exact ⟨1+n,u,run,result,by simpa only [Nat.add_assoc] using toA.trans run,by simpa only [result.2.1,Nat.add_assoc] using after⟩
  have origin : atStep 0 t := ⟨path,by simpa only [prepared.rip,Nat.add_zero] using nestedEntry base⟩
  obtain ⟨k,u,run,⟨_,atU⟩,ready⟩ := Ecdh.prepare_tracked pre prepared scalar hooks origin
  exact ⟨k,u,run,ready,ready.rip ▸ atU⟩

include v rc ep call machine valid fp cursor in
/-- Run the ECDH routine through the return from its shared projective multiply loop. -/
theorem ecdh_through_multiply {tick s point d live} (selectRows : EcdhFieldSelectRows)
    (addRows : EcdhPointAddRows) (radixRows : EcdhRadixRows) (loopRows : ProjectiveLoopRows)
    (base : EcdhAt v tick 0x100000 live) (path : Advances (returnBoundary initial) tick initial s)
    (pre : Ecdh.Pre s (returnBoundary initial)) (start : stackPtr s = stackPtr initial-512)
    (input : s.regValue .rsi = stackPtr initial-160) (peer : s.regValue .rdx = stackPtr initial-336)
    (scalar : SecretKeyFromBytes.Scalar.Nat256At s (s.regValue .rsi) d) (affine : Sec1.AffineAt s (s.regValue .rdx) point)
    (grow : ∀ x : BitVec 64, (initial.external[x]?).isSome → (s.external[x]?).isSome) :
    ∃ k u, Advances (returnBoundary initial) k s u ∧ Ecdh.Multiplied s u
      (Projective.Multiply.model (ProjectiveWrapper.Decode.projective point) d) ∧ EcdhAt v (tick+k) 0x100340 (fun _ => False) := by
  obtain ⟨n,a,sa,first,atA⟩ := ecdh_dh_initial selectRows v rc ep call machine valid fp cursor base path pre start peer affine grow
  obtain ⟨m,b,ab,prepared,atB⟩ := ecdh_prepare_table addRows v rc ep call machine valid fp cursor atA (path.trans sa)
    path (by omega) pre start first
  obtain ⟨k,c,bc,ready,atC⟩ := ecdh_loop_arguments v rc ep call machine valid fp cursor radixRows atB
    ((path.trans sa).trans ab) path (by omega) pre start input scalar prepared
  obtain ⟨l,u,cu,result,after⟩ := ecdh_multiply_loop loopRows v rc ep call machine valid fp cursor atC
    (((path.trans sa).trans ab).trans bc) pre start ready
  exact ⟨n+m+k+(1+l),u,((sa.trans ab).trans bc).trans cu,result,by simpa only [Nat.add_assoc] using after⟩

end
end ProvableZdr.Gate.CryptoBridge.P256Body
