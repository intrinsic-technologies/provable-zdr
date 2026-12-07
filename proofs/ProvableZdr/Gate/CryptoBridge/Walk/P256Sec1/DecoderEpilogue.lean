import ProvableZdr.Gate.CryptoBridge.Walk.P256Sec1.DecoderHeader
import ProvableZdr.Gate.CryptoBridge.Walk.NestedRestores
import P256.Proofs.Sec1.Decode.Epilogue

namespace ProvableZdr.Gate.CryptoBridge.P256Body
open Proof Proof.Crypto Spec Spec.Gate X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open Prelude P256.Proofs.Program P256.Proofs.Sec1 P256.Proofs.Sec1.Wrapper
attribute [local instance] bodyBindings

/-- Restore the decoder's four saved registers and pair its RET to the outer
wrapper. The returned memory still contains the decoded public-key result. -/
theorem sec1_decoder_epilogue {h e ret state initial input f g n m tick s t live}
    (v : EntryView e.after initial) (rc : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall .p256 e ret) (machine : MachineReady initial) (valid : sec1Op.valid initial input) (fp : Footprint v .p256)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (decoder : DecoderEntry initial s input (returnBoundary initial)) (entered : Advances (returnBoundary initial) 21 initial s)
    (earlier : 21 ≤ tick) (toT : Advances (returnBoundary initial) tick initial t) (ran : ∃ fuel, Advances (returnBoundary initial) fuel s t)
    (st : Decode.Frame s t) (ip : t.RIP = 0x10e696) (atT : Sec1At v tick 0x10e696 live)
    (value : PublicKeyResultAt t (s.regValue .rdi) (P256.Spec.Points.decodePublicKey input)) :
    ∃ u, Advances (returnBoundary initial) 7 t u ∧ CalleeResult s u (returnBoundary initial) 80 3680 ∧
      PublicKeyResultAt u (s.regValue .rdi) (P256.Spec.Points.decodePublicKey input) ∧
      Sec1At v (tick+7) (returnBoundary s).rip (fun _ => False) := by
  have key : (operation .sec1).2.image ≠ .aesGcm := by decide
  have pre : DecodePre s (returnBoundary initial) input := ⟨decoder.pre,decoder.inputBytes,decoder.length⟩
  have within (a) (hit : (Stack.region s 3680).Contains a) := Sec1.decoderInside v call valid decoder (.inr hit)
  obtain ⟨⟨a,two,spA⟩,⟨z,six,spZ,word⟩,u,seven,result,memory⟩ := Decode.finish_exact pre st ip ran
  have p1 : Sec1At v (tick+1) 0x10e699 live := atT.step key v rc ep call machine valid fp src
    (action := .keep) (by check_register_row) (fun _ h => h)
  have p2 : Sec1At v (tick+2) 0x10e6a0 := p1.step key v rc ep call machine valid fp src
    (action := .write (fun _ => True)) (by check_register_row) (fun _ _ => trivial)
  obtain ⟨p3,s3⟩ := RegisterEffect.AtPC.popWithin (w := .sec1) key v rc ep call machine valid fp src entered
    (by omega) pre.stack within p2 (len := 1) (dst := 3) (depth := 24) (StackRow.register rfl rfl rfl)
    (fun here => by cases Option.some.inj (here.rawAdvances.1.symm.trans (toT.trans two)); exact spA) (by decide)
  obtain ⟨p4,s4⟩ := RegisterEffect.AtPC.popWithin (w := .sec1) key v rc ep call machine valid fp src entered
    (by omega) pre.stack within p3 (len := 2) (dst := 12) (depth := 16) (StackRow.register rfl rfl rfl) s3 (by decide)
  obtain ⟨p5,s5⟩ := RegisterEffect.AtPC.popWithin (w := .sec1) key v rc ep call machine valid fp src entered
    (by omega) pre.stack within p4 (len := 2) (dst := 14) (depth := 8) (StackRow.register rfl rfl rfl) s4 (by decide)
  obtain ⟨p6,_⟩ := RegisterEffect.AtPC.popWithin (w := .sec1) key v rc ep call machine valid fp src entered
    (by omega) pre.stack within p5 (len := 2) (dst := 15) (depth := 0) (StackRow.register rfl rfl rfl) s5 (by decide)
  have p7 := RegisterEffect.AtPC.returnWithin (w := .sec1) key v rc ep call machine valid fp src entered
    (by omega) pre.stack within p6 (target := (returnBoundary s).rip) (depth := 0) ⟨_,rfl,rfl⟩
    (fun here => by
      cases Option.some.inj (here.rawAdvances.1.symm.trans (toT.trans six))
      exact ⟨by simpa using spZ,word⟩) (by decide) (inProgram_low pre.returnInProgram)
  exact ⟨u,seven,result,value.of_bytes_eq (fun _ _ => by rw [memory]),nestedEntry p7⟩

end ProvableZdr.Gate.CryptoBridge.P256Body
