import P256.Proofs.Ecdh.Normalize.Finish.Prepare.Result
import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.NormalizeBlocks
import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.ProjectiveCopy

namespace ProvableZdr.Gate.CryptoBridge.P256Body
open Proof Proof.Crypto Prelude Spec Spec.Gate X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open P256.Spec.Program P256.Spec.Program.Routines P256.Proofs P256.Proofs.Program Ecdh.Normalize
attribute [local instance] bodyBindings

/-- Save the normalized coordinates, then copy the constant used for the point at infinity. -/
theorem ecdh_save_coordinates {h e ret outer initial args f g n m tick s t point live}
    (v : EntryView e.after initial) (rc : Reached installed h e.before) (ep : Endpoint installed h e.before outer)
    (call : CryptoCall .p256 e ret) (machine : MachineReady initial) (valid : ecdhOp.valid initial args)
    (fp : Footprint v .p256) (cursor : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (base : EcdhAt v tick 0x100447 live) (path : Advances (returnBoundary initial) tick initial t)
    (pre : Ecdh.Pre s (returnBoundary initial)) (start : stackPtr s = stackPtr initial-512)
    (state : Ecdh.Normalize.Coordinates s t (returnBoundary initial) point) :
    ∃ u, Advances (returnBoundary initial) 36 t u ∧ EcdhAt v (tick+36) 0x1004bb live ∧
      Finish.Prepared s u (returnBoundary initial) point := by
  obtain ⟨a,b,ta,cut,ab,saved⟩ := Finish.save_coordinates_exact pre.toCalleePre state
  have atA := ecdh_save_xy_arguments v rc ep call machine valid fp cursor base path state.rip
    (by rw [state.rsp,start,BitVec.sub_sub]; rfl)
  have srcA := cut.input.trans (Ecdh.Initial.frame_address s 248 (by decide))
  have dstA := cut.output.trans (Ecdh.Initial.frame_address s 1016 (by decide))
  have source : a.regValue .rsi = stackPtr initial-2320 := by rw [srcA,start,BitVec.sub_sub]; rfl
  have watched := ecdh_nested_reads v rc ep call valid fp cursor (bytes := 72) (offset := 2320) source (by decide) (by decide)
  have atB := ecdh_copy_words v rc ep call machine valid fp cursor (words := 9) (off := 0x496) (destination := 1040)
    ⟨_,rfl,rfl,rfl,rfl⟩ (by decide) (by decide +kernel) (by decide) atA (path.trans ta) pre start cut.frame cut.rip dstA
    (by decide) (by decide) cut.count cut.readable cut.disjoint (by
      intro i hi
      have h := watched ⟨i,hi⟩
      simpa only [registerRegion,BitVec.ofNat_add,BitVec.ofNat_toNat,BitVec.setWidth_eq] using h)
  obtain ⟨c,u,bc,constant,cu,result⟩ := Finish.prepare_saved_exact pre.toCalleePre saved
  have toB := (path.trans ta).trans ab
  have atC := ecdh_zero_point_arguments v rc ep call machine valid fp cursor atB toB saved.rip
    (by rw [saved.rsp,start,BitVec.sub_sub]; rfl)
  have atU := ecdh_copy_words v rc ep call machine valid fp cursor (words := 9) (off := 0x4b8) (destination := 1808)
    ⟨_,rfl,rfl,rfl,rfl⟩ (by decide) (by decide +kernel) (by decide) atC (toB.trans bc) pre start constant.frame constant.rip
    (constant.output.trans (Ecdh.Initial.frame_address s 248 (by decide)))
    (by decide) (by decide) constant.count constant.readable constant.disjoint (by
      intro i hi
      rw [constant.input]
      have readable := P256.Proofs.PublicPoint.Normalize.Finish.constant_readable valid.choose_spec.programLoaded
      have small : i < 2^64 := by omega
      have addr : ((0x2024f0 : BitVec 64)+BitVec.ofNat 64 i).toNat = 0x2024f0+i := by
        rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt small,Nat.mod_eq_of_lt (by change 0x2024f0+i<2^64; omega)]
        rfl
      exact fp.ram _ (by rw [addr]; omega) (.inr (by rw [addr]; omega)) (readable.mem i hi))
  exact ⟨u,((ta.trans ab).trans bc).trans cu,atU,result⟩

end ProvableZdr.Gate.CryptoBridge.P256Body
