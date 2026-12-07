import P256.Proofs.Sec1.Wrapper.Success.Relocate
import P256.Proofs.Sec1.Wrapper.Success.Sites
import P256.Proofs.Sec1.Wrapper.Success.Return
import ProvableZdr.Gate.CryptoBridge.Walk.P256Sec1.Guards
import ProvableZdr.Gate.CryptoBridge.Walk.P256Nested
import ProvableZdr.Gate.CryptoBridge.Walk.CopyRepeat

namespace ProvableZdr.Gate.CryptoBridge.P256Body
open Proof Proof.Crypto Spec Spec.Gate X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open Prelude P256.Proofs.Program P256.Proofs.Sec1.Wrapper
attribute [local instance] bodyBindings

section
variable {h e ret state initial input f g n m}
variable (v : EntryView e.after initial) (rc : Reached installed h e.before)
  (ep : Endpoint installed h e.before state) (call : CryptoCall .p256 e ret)
  (machine : MachineReady initial) (valid : sec1Op.valid initial input) (fp : Footprint v .p256)
  (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)

include v rc ep call machine valid fp src in
/-- Copy nine words of affine representation between disjoint stack slots
and push the serializer return address. -/
theorem sec1_serializer_call {tick s point} (base : Sec1At v tick 0x10184b)
    (path : Advances (returnBoundary initial) tick initial s) (st : ReturnState initial s)
    (ip : s.RIP = 0x10184b) (affine : P256.Proofs.Sec1.AffineAt s (stackPtr initial - 224) point) :
    ∃ t u, Advances (returnBoundary initial) (tick+17) initial u ∧
      ReturnState initial t ∧ Success.Called initial t u Success.serializeSite ∧
      P256.Proofs.Sec1.AffineAt u (u.regValue .rsi) point ∧ u.regValue .rdx = 0 ∧
      t.regValue .rbx = s.regValue .rbx ∧ t.regValue .r14 = s.regValue .r14 ∧
      Sec1At v (tick+17) 0x110d70 := by
  have key : (operation .sec1).2.image ≠ .aesGcm := by decide
  have raw := valid.choose_spec
  have outside := outer_boundary raw machine.2 machine.1
  obtain ⟨⟨a,four,pcA,source,destination,loop⟩, t,sixteen,stT,pcT,si,di,zero,affT,frame⟩ :=
    Success.relocate_exact raw st outside ip affine
  have p1 : Sec1At v (tick+1) 0x101850 := base.step key v rc ep call machine valid fp src
    (action := .keep) (by check_register_row) (fun _ h => h)
  have p2 : Sec1At v (tick+2) 0x101858 := p1.step key v rc ep call machine valid fp src
    (action := .keep) (by check_register_row) (fun _ h => h)
  have p3 : Sec1At v (tick+3) 0x10185d := p2.step key v rc ep call machine valid fp src
    (action := .keep) (by check_register_row) (fun _ h => h)
  have p4 : Sec1At v (tick+4) 0x101860 := p3.step key v rc ep call machine valid fp src
    (action := .keep) (by check_register_row) (fun _ h => h)
  have stack := stackOfValid .sec1 valid
  have rep : Sec1At v (tick+13) 0x101863 := by
    apply CopyRepeat.copyPhasePrefix (w := .sec1) key v rc ep call machine valid fp src .words
      (count := 9) ⟨_,rfl,rfl,rfl,rfl⟩ p4 (path.trans four) pcA loop.counter (fun _ => loop)
    · exact boundary_ne_program outside (inProgram_of_textOffset 0x1860 (by decide))
    · exact boundary_ne_program outside (inProgram_of_textOffset 0x1863 (by decide))
    · intro j hj
      have low := loop.srcLow
      have short : j < 72 := hj
      have idx : (BitVec.ofNat 64 j).toNat = j := Nat.mod_eq_of_lt (by omega)
      apply ScalarStore.watchFootprint fp src (keyResidentAtCall .sec1 v rc ep call fp)
      · rw [BitVec.toNat_add_of_lt (by rw [idx]; omega),idx]
        omega
      · apply stackBytesInside .sec1 v call stack (offset := 224) (bytes := 72) (by decide) (by decide)
        exact ⟨j,short,congrArg (fun addr => addr + BitVec.ofNat 64 j) source⟩
    · intro j hj
      apply stackBytesInsideEntry (im := .p256) .sec1 v stack (offset := 96) (bytes := 72) (by decide) (by decide)
      exact ⟨j,hj,congrArg (fun addr => addr + BitVec.ofNat 64 j) destination⟩
  have p14 : Sec1At v (tick+14) 0x101866 := rep.step key v rc ep call machine valid fp src
    (action := .keep) (by check_register_row) (fun _ h => h)
  have p15 : Sec1At v (tick+15) 0x101869 := p14.step key v rc ep call machine valid fp src
    (action := .keep) (by check_register_row) (fun _ h => h)
  have p16 : Sec1At v (tick+16) 0x10186b := p15.step key v rc ep call machine valid fp src
    (action := .write GuardOp.live) (by check_register_row) (fun _ h => h)
  have callPC : StackPush.Located table (Sec1.inside e) _ _ _ _ _ (tick+16) GuardOp.live 0x10186b 232 :=
    ⟨p16.paired, fun here => by
      cases Option.some.inj (here.rawAdvances.1.symm.trans (path.trans sixteen))
      exact ⟨pcT,stT.rsp⟩⟩
  have nested := callPC.push key v rc ep call machine valid fp src (value := .imm 0x101870) (target := 0x110d70)
    (StackPush.register rfl rfl rfl) (fun a hs hp => call_stack_avoids raw a hs (.inr hp)) (by decide) (by decide)
  obtain ⟨u,called⟩ := Success.call raw outside stT Success.serializeSite pcT si di
  refine ⟨t,u,(path.trans sixteen).trans called.execution,stT,called,?_,
    (called.registers .rdx (by decide)).trans zero,frame.read (n := 64) (r := 3) (by simp),
    frame.read (n := 64) (r := 14) (by simp),⟨nested.paired,fun here => (nested.position here).1⟩⟩
  rw [called.input]
  exact affT.of_bytes_eq (called.bytes 96 65 (by decide) (by decide))

end
end ProvableZdr.Gate.CryptoBridge.P256Body
