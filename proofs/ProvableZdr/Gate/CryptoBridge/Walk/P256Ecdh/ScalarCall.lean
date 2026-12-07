import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.ScalarCopy
import ProvableZdr.Gate.CryptoBridge.Walk.P256Nested
import P256.Proofs.EcdhWrapper.Scalar.Entry

namespace ProvableZdr.Gate.CryptoBridge.P256Body
open Proof Proof.Crypto Spec Spec.Gate X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open Prelude P256.Spec P256.Spec.Program P256.Spec.Program.Routines P256.Proofs.Program P256.Proofs.EcdhWrapper
attribute [local instance] bodyBindings


/-- Result of the shared scalar decoder at 0x112ed0, including its validity tag. -/
abbrev EcdhScalarRows : Prop :=
  ∀ bytes : ByteArray,
    NestedRows 0x112ed0 33 72 (fun s => [registerRegion s .rsi 32])
      (fun s b => CalleePre s b 0x112ed0 32 33 72 ∧ (registerRegion s .rsi 32).HasBytes s.external bytes)
      (fun s t => P256.Proofs.SecretKeyFromBytes.Scalar.Nat256At t (s.regValue .rdi) (Arith.uint bytes) ∧
        t.external[s.regValue .rdi + 32]? = some (if Arith.uint bytes < Operations.domain.n then 1 else 0) ∧
        t.regValue .rax = s.regValue .rdi)

section
variable {h e ret state initial args f g n m}
variable (v : EntryView e.after initial) (rc : Reached installed h e.before)
  (ep : Endpoint installed h e.before state) (call : CryptoCall .p256 e ret)
  (machine : MachineReady initial) (valid : ecdhOp.valid initial args) (fp : Footprint v .p256)
  (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)

include v rc ep call machine valid fp src in
/-- Sixteen bytes of descriptor tables select the scalar and peer. At tick 44
the CALL has pushed its own return word and the scalar decoder has its raw precondition. -/
theorem ecdh_scalar_entry (entry : e.after.RIP.toNat = ecdhOp.entry) (obs : ecdhOp.observed e.after args) :
    ∃ t, Advances (returnBoundary initial) 44 initial t ∧ Scalar.Entry initial t args.1 ∧
      t.regValue .rsi = stackPtr initial-392 ∧ EcdhAt v 44 0x112ed0 := by
  have key : (operation .ecdh).2.image ≠ .aesGcm := by decide
  have raw := valid.choose_spec
  obtain ⟨s,path,stage,at23⟩ := ecdh_guard_rows v rc ep call machine valid fp src entry obs
  obtain ⟨u,c,setup,copied,toC,at40⟩ := ecdh_scalar_copy v rc ep call machine valid fp src obs at23 path stage
  obtain ⟨t,four,input,entered⟩ := Scalar.enter_from_copy machine.1 machine.2 raw stage toC setup copied
  have keeps : AgreesExcept [.reg 13,.mem (stackPtr s+32) 8,.mem (stackPtr s+40) 8,.rip] s u := by
    simpa [Copy.setupEffect,Effect.components,Write.component,Operand.component] using setup.agrees
  have sp := copied.rsp.trans ((keeps.read (n := 64) (r := 4) (by simp)).trans stage.rsp)
  have p40 : StackPush.Located table _ _ _ _ _ _ 40 GuardOp.live 0x10687d 504 :=
    ⟨at40.paired,fun here => (show _root_.Crypto.RawPrefix (returnBoundary initial) initial 40
      (fun r => r.RIP = 0x10687d ∧ stackPtr r = stackPtr initial-504) from ⟨c,toC,copied.rip,sp⟩).atState here.rawAdvances.1⟩
  have at41 : EcdhAt v 41 0x106885 := at40.step key v rc ep call machine valid fp src
    (action := .keep) (by check_register_row) (fun _ h => h)
  have p41 := RegisterEffect.AtPC.withStack src p40 at41 ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩
  have at42 : EcdhAt v 42 0x10688a := at41.step key v rc ep call machine valid fp src
    (action := .keep) (by check_register_row) (fun _ h => h)
  have p42 := RegisterEffect.AtPC.withStack src p41 at42 ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩
  have at43 : EcdhAt v 43 0x10688d := at42.step key v rc ep call machine valid fp src
    (action := .keep) (by check_register_row) (fun _ h => h)
  have p43 := RegisterEffect.AtPC.withStack src p42 at43 ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩
  have pushed := p43.push key v rc ep call machine valid fp src (target := 0x112ed0) (value := .imm 0x106892)
    (StackPush.register rfl rfl rfl) (fun a hit inTable => call_stack_avoids raw a hit (.inr inTable))
    (by decide) (by decide)
  exact ⟨t,toC.trans four,entered,input,pushed.paired,fun here => (pushed.position here).1⟩

include v rc ep call machine valid fp src in
/-- Return from scalar decoding on the same post-state as the shared provider.
The nested scratch, input and output all lie within this ECDH call's original stack. -/
theorem ecdh_scalar_return (provider : EcdhScalarRows) (entry : e.after.RIP.toNat = ecdhOp.entry)
    (obs : ecdhOp.observed e.after args) :
    ∃ n s t, Scalar.Entry initial s args.1 ∧ Advances (returnBoundary initial) 44 initial s ∧
      Advances (returnBoundary initial) n s t ∧ CalleeResult s t (returnBoundary initial) 33 72 ∧
      P256.Proofs.SecretKeyFromBytes.Scalar.Nat256At t (stackPtr initial-128) (Arith.uint args.1) ∧
      t.external[stackPtr initial-96]? = some 1 ∧ t.regValue .rax = stackPtr initial-128 ∧
      EcdhAt v (44+n) 0x106892 (fun _ => False) := by
  obtain ⟨s,path,st,input,base⟩ := ecdh_scalar_entry v rc ep call machine valid fp src entry obs
  have key : (operation .ecdh).2.image ≠ .aesGcm := by decide
  have stack := stackOfValid .ecdh valid
  have bound : 4104 ≤ (stackPtr initial).toNat := (stack_bounds stack).1
  have low : (stackPtr initial).toNat + 8 < 2^32 := (stack_bounds stack).2
  have ip := v.registers .rsp
  change stackPtr initial = stackPtr e.after at ip
  have sub392 : (stackPtr initial-392).toNat = (stackPtr initial).toNat-392 := stack_sub_toNat stack (by decide : 392 ≤ 4104)
  have sub128 : (stackPtr initial-128).toNat = (stackPtr initial).toNat-128 := stack_sub_toNat stack (by decide : 128 ≤ 4104)
  have sub512 : (stackPtr initial-512).toNat = (stackPtr initial).toNat-512 := stack_sub_toNat stack (by decide : 512 ≤ 4104)
  let inside := Wrapper.ecdh.writeFootprint (CryptoImage.p256.output e.after)
    (stackPtr e.after).toNat (stackPtr e.after).toNat
  have insideStack {a} (lo : (stackPtr initial).toNat-4104 ≤ a) (hi : a < (stackPtr initial).toNat) :
      inside a := Or.inr (Or.inl ⟨ip ▸ lo, ip ▸ hi⟩)
  have reads : v.Covers (registerRegion s .rsi 32) := by
    intro i
    have short : i.val < 32 := i.isLt
    change v.watch (BitVec.ofNat 64 ((s.regValue .rsi).toNat + i.val))
    rw [input,sub392]
    apply ScalarStore.watchFootprint fp src (keyResidentAtEntry .ecdh v rc ep call fp)
    · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      omega
    · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      exact insideStack (by omega) (by omega)
  have dest : ∀ a : Nat, (registerRegion s .rdi 33).Contains a ∨ (Stack.region s 72).Contains a → inside a := by
    intro a hit
    rcases hit with hit | hit
    · change (s.regValue .rdi).toNat ≤ a ∧ a < (s.regValue .rdi).toNat + 33 at hit
      rw [st.output,sub128] at hit
      exact insideStack (by omega) (by omega)
    · change (stackPtr s).toNat-72 ≤ a ∧ a < (stackPtr s).toNat-72+((stackPtr s).toNat+8-((stackPtr s).toNat-72)) at hit
      rw [st.rsp,sub512] at hit
      exact insideStack (by omega) (by omega)
  obtain ⟨n,t,run,result,⟨scalar,tag,rax⟩,after⟩ := provider args.1 .ecdh rfl args v rc ep call machine valid fp
    src path (nestedEntry base) ⟨st.pre,st.bytes⟩ (by simpa using reads) dest
  have range := ((arguments_iff args.1 args.2).mp valid.choose_spec.argumentsValid).2.2.1
  rw [st.output, if_pos range] at tag
  have addr : stackPtr initial-128+32 = stackPtr initial-96 := by
    simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]; rfl
  rw [addr] at tag
  exact ⟨n,s,t,st,path,run,result,st.output ▸ scalar,tag,rax.trans st.output,st.ret ▸ after⟩

end
end ProvableZdr.Gate.CryptoBridge.P256Body
