import ProvableZdr.Gate.CryptoBridge.Walk.P256Sec1.LimbIteration
import ProvableZdr.Gate.CryptoBridge.Walk.NestedRestores
import P256.Proofs.Sec1.Affine.Uncompressed.Parse.Selector.Return

namespace ProvableZdr.Gate.CryptoBridge.P256Body.Sec1
open Proof Proof.Crypto Spec Spec.Gate X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open Prelude P256.Proofs.Program P256.Proofs.Program.LimbSelect P256.Proofs.Sec1.Affine.Uncompressed.Parse
attribute [local instance] bodyBindings

/-- Physical and raw executions of the four-limb selector agree on the
selected bytes, including the in-place destination when the choice is zero. -/
theorem limbRowsLow8 (select : Bool) :
    NestedRows 0x1191c0 32 80 (fun s => [registerRegion s .rdx 32,registerRegion s .rdi 32])
      (fun s b => LimbSelect.Pre s b ∧ (s.regValue .r8).setWidth 8 = (if select then 1 else 0))
      (fun s t => SelectedBytesAt s t select) := by
  intro w image args h e ret state initial f g n m j s v
  dsimp only
  intro rc ep call machine valid fp src entered base hp reads inside
  have key : (operation w).2.image ≠ .aesGcm := fun ha => by simp [image] at ha
  have pre := hp.1
  obtain ⟨t,run0,state0,ip0,at0⟩ := limbEntry image key v rc ep call machine valid fp src entered base pre hp.2
    (fun a ha => inside a (.inr ha))
  have advance {tick u i} (upto : Advances (returnBoundary initial) tick s u)
      (loop : LoopState s u select i) (small : i < 4) (ip : u.RIP = 0x1191f0)
      (site : BodyAt w key v (j+tick) 0x1191f0 GuardOp.live) :=
    limbIteration image key v rc ep call machine valid fp src entered (Nat.le_add_right _ _) (entered.trans upto) pre
      (reads _ (by simp)) (reads _ (by simp)) (fun a hit => inside a (.inl hit)) loop small ip site
  obtain ⟨a,r1,s1,ip1,p1⟩ := advance run0 state0 (by decide) ip0 at0
  have run1 := run0.trans r1
  obtain ⟨b,r2,s2,ip2,p2⟩ := advance run1 s1 (by decide) ip1 (by simpa [Nat.add_assoc] using p1)
  have run2 := run1.trans r2
  obtain ⟨c,r3,s3,ip3,p3⟩ := advance run2 s2 (by decide) ip2 (by simpa [Nat.add_assoc] using p2)
  have run3 := run2.trans r3
  obtain ⟨d,r4,s4,ip4,p4⟩ := advance run3 s3 (by decide) ip3 (by simpa [Nat.add_assoc] using p3)
  have run4 : Advances (returnBoundary initial) 44 s d := run3.trans r4
  obtain ⟨⟨z,one,sp,word⟩,u,two,result,bytes⟩ := Selector.finish pre s4 ip4 ⟨44,run4⟩
  have before : BodyAt w key v (j+44) 0x11920a GuardOp.live := by simpa [Nat.add_assoc] using p4
  have epilogue : BodyAt w key v (j+45) 0x11920e GuardOp.live := before.step key v rc ep call machine valid fp src
    (action := .write (fun _ => True)) (forWrapper image (fun tbl => RegisterEffect.Registered tbl _ _ _) (by check_register_row))
    (fun _ _ => trivial)
  have returned := RegisterEffect.AtPC.returnWithin key v rc ep call machine valid fp src entered (by omega) pre.stack
    (fun a hit => inside a (.inr hit)) epilogue (target := (returnBoundary s).rip) (depth := 0)
    (forWrapper image (fun tbl => ∃ row, tbl.lookup 0x11920e = some row ∧ row.bytes = [0xc3]) ⟨_,rfl,rfl⟩)
    (fun here => by
      cases Option.some.inj (here.rawAdvances.1.symm.trans (entered.trans (run4.trans one)))
      exact ⟨by simpa using sp,word⟩) (by decide) (inProgram_low pre.returnInProgram)
  exact ⟨46,u,run4.trans two,result,bytes,nestedEntry returned⟩

theorem limbRows (select : Bool) :
    NestedRows 0x1191c0 32 80 (fun s => [registerRegion s .rdx 32,registerRegion s .rdi 32])
      (fun s b => LimbSelect.Pre s b ∧ s.regValue .r8 = (if select then 1 else 0))
      (fun s t => SelectedBytesAt s t select) := by
  intro w image args h e ret state initial f g n m j s v key body inside b atRow
  intro rc ep call machine valid fp src entered base hp reads contained
  apply limbRowsLow8 select w image args v rc ep call machine valid fp src entered base _ reads contained
  refine ⟨hp.1, ?_⟩
  rw [hp.2]
  cases select <;> rfl

end ProvableZdr.Gate.CryptoBridge.P256Body.Sec1
