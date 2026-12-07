import ProvableZdr.Gate.CryptoBridge.Walk.P256Sec1.DecoderBuffer
import ProvableZdr.Gate.CryptoBridge.Walk.P256Sec1.DecoderRelocation
import P256.Proofs.Sec1.Decode.Prepare.Copy
import P256.Proofs.Sec1.Decode.ReturnInput
import P256.Proofs.Program.CalleeStackRegion

namespace ProvableZdr.Gate.CryptoBridge.P256Body
open Proof Proof.Crypto Spec Spec.Gate X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open Prelude P256.Proofs.Program P256.Proofs.Sec1 P256.Proofs.Sec1.Decode P256.Proofs.Sec1.Decode.Prepare
open P256.Proofs.Sec1.Wrapper
attribute [local instance] bodyBindings

/-- Invoke the same uncompressed affine decoder as ECDH. All of its output,
scratch stack and 65 input bytes lie in the public-key decoder's own frame. -/
theorem sec1_after_affine {h e ret state initial input f g n m} (affine : UncompressedAffineRows)
    (v : EntryView e.after initial) (rc : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall .p256 e ret) (entry : e.after.RIP.toNat = sec1Op.entry) (machine : MachineReady initial)
    (valid : sec1Op.valid initial input) (obs : sec1Op.observed e.after input) (fp : Footprint v .p256)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after) :
    ∃ s j u, Advances (returnBoundary initial) 21 initial s ∧ 21 ≤ j ∧
      DecoderEntry initial s input (returnBoundary initial) ∧ Advances (returnBoundary initial) j initial u ∧
      (∃ fuel, Advances (returnBoundary initial) fuel s u) ∧ Decode.Frame s u ∧ u.RIP = 0x10e632 ∧
      u.regValue .r15 = s.regValue .rdi ∧ u.regValue .r12 = 0 ∧
      AffineResultAt u (stackPtr s-312) (P256.Spec.Points.decodePoint input) ∧
      u.external[stackPtr s-156]? = some (input.data[0]?.getD 0) ∧ Sec1At v j 0x10e632 (fun _ => False) := by
  have key : (operation .sec1).2.image ≠ .aesGcm := by decide
  obtain ⟨s,j,t,toS,earlier,decoder,toT,⟨n0,first⟩,buffer,base⟩ := sec1_decoder_buffer v rc ep call entry machine valid obs fp src
  have pre : DecodePre s (returnBoundary initial) input := ⟨decoder.pre,decoder.inputBytes,decoder.length⟩
  obtain ⟨a,thirtySix,stA,r15,r12⟩ := prepare_affine_call_exact pre buffer
  have loc : StackPush.Located table (Sec1.inside e) _ _ _ _ _ j GuardOp.live 0x10e561 552 :=
    ⟨base.paired,fun here => by
      cases Option.some.inj (here.rawAdvances.1.symm.trans toT)
      refine ⟨buffer.rip,?_⟩
      rw [buffer.rsp,decoder.rsp,BitVec.sub_sub]; rfl⟩
  have p36 := Sec1.decoderRelocation v rc ep call machine valid fp src loc
  have toA := toT.trans thirtySix
  have locA : StackPush.Located table (Sec1.inside e) _ _ _ _ _ (j+36) GuardOp.live 0x10e62d 552 :=
    ⟨p36.paired,fun here => by
      cases Option.some.inj (here.rawAdvances.1.symm.trans toA)
      refine ⟨stA.rip,?_⟩
      rw [stA.rsp,decoder.rsp,BitVec.sub_sub]; rfl⟩
  have pushed := locA.push key v rc ep call machine valid fp src (value := .imm 0x10e632) (target := 0x1100d0)
    (StackPush.register rfl rfl rfl) (fun a ha hp => call_stack_avoids valid.choose_spec a ha (.inr hp)) (by decide) (by decide)
  have atCall : Sec1At v (j+37) 0x1100d0 := ⟨pushed.paired,fun here => (pushed.position here).1⟩
  obtain ⟨c,one,_,effect,rawPre⟩ := affine_call pre stA
  have sp : stackPtr c = stackPtr s - 320 := by
    have atCall : stackPtr c = stackPtr a - 8 := effect.writes.1
    rw [atCall,stA.rsp,BitVec.sub_sub]; rfl
  have si := (effect.agrees.read (n := 64) (r := 6) (by simp)).trans stA.source
  have di := (effect.agrees.read (n := 64) (r := 7) (by simp)).trans stA.destination
  have sub := affineLayout.regions_within pre.stack sp si di
  have reads : v.Covers (registerRegion c .rsi 65) := by
    intro i
    let addr := (registerRegion c .rsi 65).start + i.val
    have hit : (registerRegion c .rsi 65).Contains addr := ⟨Nat.le_add_right _ _,Nat.add_lt_add_left i.isLt _⟩
    have inStack := sub _ (by simp) _ hit
    have high := inStack.2
    rw [stack_region_end] at high
    have lim := (stack_bounds pre.stack).2
    have repr : (BitVec.ofNat 64 addr).toNat = addr := Nat.mod_eq_of_lt (by omega)
    apply ScalarStore.watchFootprint fp src (keyResidentAtEntry .sec1 v rc ep call fp)
    · rw [repr]; omega
    · rw [repr]; exact Sec1.decoderInside v call valid decoder (.inr inStack)
  have writes (a : Nat) (hit : (registerRegion c .rdi 80).Contains a ∨ (Stack.region c 3360).Contains a) : Sec1.inside e a := by
    apply Sec1.decoderInside v call valid decoder ∘ Or.inr
    rcases hit with dst | tmp
    · exact sub _ (by simp) _ dst
    · exact sub _ (by simp) _ tmp
  obtain ⟨count,u,ran,result,value,atU⟩ := affine input obs.2.1 obs.2.2 .sec1 rfl input v rc ep call machine valid fp src
    (toA.trans one) (nestedEntry atCall) rawPre (by intro r hr; simpa using (List.mem_singleton.mp hr) ▸ reads) writes
  obtain ⟨stU,ipU,point⟩ := affine_result pre stA effect result value
  have retC : (returnBoundary c).rip = 0x10e632 := (callEffect_stack effect).1
  rw [retC] at atU
  exact ⟨s,j+37+count,u,toS,by omega,decoder,(toA.trans one).trans ran,⟨_,((first.trans thirtySix).trans one).trans ran⟩,stU,ipU,
    (result.calleeSaved .r15 (by simp)).trans ((effect.agrees.read (n := 64) (r := 15) (by simp)).trans r15),
    (result.calleeSaved .r12 (by simp)).trans ((effect.agrees.read (n := 64) (r := 12) (by simp)).trans r12),
    point,affine_prefix stA effect rawPre result,atU⟩

end ProvableZdr.Gate.CryptoBridge.P256Body
