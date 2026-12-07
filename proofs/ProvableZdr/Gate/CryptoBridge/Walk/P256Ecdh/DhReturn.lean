import P256.Proofs.Ecdh.Normalize.ReturnWord
import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.StackMoves
import ProvableZdr.Gate.Proof.Crypto.Hkdf.NestedReturn

namespace ProvableZdr.Gate.CryptoBridge.P256Body
open Proof Proof.Crypto Prelude Spec Spec.Gate X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open P256.Spec.Program.Routines P256.Proofs P256.Proofs.Program Ecdh.Normalize.Return
attribute [local instance] bodyBindings

/-- Restore the ECDH frame and return across the inner boundary to the wrapper. -/
theorem ecdh_dh_return {h e ret outer initial args f g n m tick s t live}
    (v : EntryView e.after initial) (rc : Reached installed h e.before) (ep : Endpoint installed h e.before outer)
    (call : CryptoCall .p256 e ret) (machine : MachineReady initial) (valid : ecdhOp.valid initial args)
    (fp : Footprint v .p256) (cursor : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (base : EcdhAt v tick 0x10056a live) (path : Advances (returnBoundary initial) tick initial t)
    (pre : Ecdh.Pre s (returnBoundary initial)) (start : stackPtr s = stackPtr initial-512)
    (executed : ∃ fuel, Advances (returnBoundary initial) fuel s t)
    (frame : Ecdh.Frame s t) (rip : t.RIP = 0x10056a) :
    ∃ u, Advances (returnBoundary initial) 9 t u ∧ CalleeResult s u (returnBoundary initial) 32 3464 ∧
      u.external = t.external ∧ EcdhAt v (tick+9) (returnBoundary s).rip (fun _ => False) := by
  have key : (operation .ecdh).2.image ≠ .aesGcm := by decide
  obtain ⟨a,one,fa,ipa,_⟩ := return_move pre.toCalleePre frame rip
  obtain ⟨b,two,effect,fb⟩ := restore_entry pre.toCalleePre fa ipa
  obtain ⟨z,six,_,word⟩ := restore_word pre.toCalleePre fb effect.rip
  obtain ⟨u,nine,result,memory⟩ := return_exact pre.toCalleePre frame rip executed
  have a1 : EcdhAt v (tick+1) 0x10056d live := base.step key v rc ep call machine valid fp cursor
    (action := .keep) (by check_register_row) (fun _ h => h)
  have a2 : EcdhAt v (tick+2) 0x100574 := a1.step key v rc ep call machine valid fp cursor
    (action := .write (fun _ => True)) (by check_register_row) (fun _ _ => trivial)
  have sp : stackPtr b = stackPtr initial-560 := by rw [fb.rsp,start,BitVec.sub_sub]; rfl
  have p0 := ecdh_locate v a2 ((path.trans one).trans two) effect.rip (depth := 560) sp
  have p1 := HkdfRows.popLocated key v rc ep call machine valid fp cursor (depth := 552) p0
    (pc := 0x100574) (len := 1) (dst := 3) (StackRow.register rfl rfl rfl) (by decide)
  have p2 := HkdfRows.popLocated key v rc ep call machine valid fp cursor (depth := 544) p1
    (pc := 0x100575) (len := 2) (dst := 12) (StackRow.register rfl rfl rfl) (by decide)
  have p3 := HkdfRows.popLocated key v rc ep call machine valid fp cursor (depth := 536) p2
    (pc := 0x100577) (len := 2) (dst := 13) (StackRow.register rfl rfl rfl) (by decide)
  have p4 := HkdfRows.popLocated key v rc ep call machine valid fp cursor (depth := 528) p3
    (pc := 0x100579) (len := 2) (dst := 14) (StackRow.register rfl rfl rfl) (by decide)
  have p5 := HkdfRows.popLocated key v rc ep call machine valid fp cursor (depth := 520) p4
    (pc := 0x10057b) (len := 2) (dst := 15) (StackRow.register rfl rfl rfl) (by decide)
  have p6 := HkdfRows.popLocated key v rc ep call machine valid fp cursor (depth := 512) p5
    (pc := 0x10057d) (len := 1) (dst := 5) (StackRow.register rfl rfl rfl) (by decide)
  have retRun := ((path.trans one).trans two).trans six
  have exit : stackPtr u = stackPtr initial-504 := by
    have h : stackPtr u = stackPtr s+8 := result.rsp
    rw [h,start]
    simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]
    rfl
  have done := HkdfRows.nestedReturn key v rc ep call machine valid fp cursor (depth := 504) p6 (by decide)
    ⟨_,rfl,rfl⟩ (fun here => by
      cases Option.some.inj (here.rawAdvances.1.symm.trans retRun)
      rw [word]
      exact inProgram_low pre.returnInProgram) (path.trans nine) result.rip exit
  have atU : EcdhAt v (tick+9) (returnBoundary s).rip := ⟨done.paired,fun here => (done.position here).1⟩
  exact ⟨u,nine,result,memory,nestedEntry atU⟩

end ProvableZdr.Gate.CryptoBridge.P256Body
