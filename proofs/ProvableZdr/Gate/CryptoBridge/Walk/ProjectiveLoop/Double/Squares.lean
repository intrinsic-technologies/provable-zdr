import ProvableZdr.Gate.CryptoBridge.Walk.ProjectiveLoop.Double.Push
import ProvableZdr.Gate.CryptoBridge.Walk.FieldSquare
import P256.Proofs.Projective.Double.Entry

set_option autoImplicit false
namespace ProvableZdr.Gate.CryptoBridge.P256Body.LoopWalk.DoubleWalk
open Proof Proof.Crypto Spec Spec.Gate Prelude X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open P256.Spec.Program P256.Proofs.Program P256.Proofs.Program.ScalarFrame
open P256.Proofs.Projective.Double
attribute [local instance] bodyBindings

private theorem args105d91 : RegisterEffect.Sequence table 3 0x105d91 (fun _ => False) 0x105d9c (fun _ => False) := by
  repeat' apply RegisterEffect.Sequence.cons (action := .keep) (by check_register_row) (fun _ hf => hf)
  exact .stop

private theorem args105da1 : RegisterEffect.Sequence table 2 0x105da1 (fun _ => False) 0x105dad (fun _ => False) := by
  repeat' apply RegisterEffect.Sequence.cons (action := .keep) (by check_register_row) (fun _ hf => hf)
  exact .stop

private theorem args105db2 : RegisterEffect.Sequence table 2 0x105db2 (fun _ => False) 0x105dbe (fun _ => False) := by
  repeat' apply RegisterEffect.Sequence.cons (action := .keep) (by check_register_row) (fun _ hf => hf)
  exact .stop

section
variable {w : Wrapper} (image : (operation w).2.image = .p256) {args : (operation w).1}
    {h e ret state initial f g n m first s} (v : EntryView e.after initial)
    (rc : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall (operation w).2.image e ret) (machine : MachineReady initial)
    (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (entered : Advances (returnBoundary initial) first initial s)
    (pre : CalleePre s (returnBoundary initial) 0x105d80 0 96 1016 .rdi)
    (inside : ∀ a, (Stack.region s 1016).Contains a → p256Owned w e a)
    (covered : v.Covers (registerRegion s .rdi 96))

include rc ep call machine valid fp src entered pre inside covered in
theorem squareSteps : SquareSteps s (returnBoundary initial) (fun n pc => P256At image v (first+n) pc (fun _ => False)) where
  registers := by
    intro tick off n stop mem base
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
    rcases mem with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
    · change P256At image v (first+(tick+3)) 0x105d9c (fun _ => False)
      simpa only [Nat.add_assoc] using RegisterEffect.Sequence.run (p256Key image) v rc ep call machine valid fp src
        (forWrapper image (fun b => RegisterEffect.Sequence b 3 0x105d91 (fun _ => False) 0x105d9c (fun _ => False)) args105d91) base
    · change P256At image v (first+(tick+2)) 0x105dad (fun _ => False)
      simpa only [Nat.add_assoc] using RegisterEffect.Sequence.run (p256Key image) v rc ep call machine valid fp src
        (forWrapper image (fun b => RegisterEffect.Sequence b 2 0x105da1 (fun _ => False) 0x105dad (fun _ => False)) args105da1) base
    · change P256At image v (first+(tick+2)) 0x105dbe (fun _ => False)
      simpa only [Nat.add_assoc] using RegisterEffect.Sequence.run (p256Key image) v rc ep call machine valid fp src
        (forWrapper image (fun b => RegisterEffect.Sequence b 2 0x105db2 (fun _ => False) 0x105dbe (fun _ => False)) args105db2) base
  square := by
    intro tick off input output x t c member path base frame one sp retEq si di cp value
    have geom : input+32 ≤ 96 ∧ output ≤ 1016 ∧ 32 ≤ output+8 := by
      simp only [squareSites,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at member
      rcases member with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;> decide
    have row : StackPush.Registered table (Extracted.textAddress+BitVec.ofNat 64 off) 0x113800
        (.imm (Extracted.textAddress+BitVec.ofNat 64 off+5)) := by
      simp only [squareSites,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at member
      rcases member with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;> exact StackPush.register rfl rfl rfl
    have atChild := pushAt image v rc ep call machine valid fp src entered pre inside path frame row base
    have inputIn : v.Covers (registerRegion c .rsi 32) := by
      have bounded := pre.outputBounded
      change (s.regValue .rdi).toNat+96 < 2^32 at bounded
      have eq : (c.regValue .rsi).toNat = (s.regValue .rdi).toNat+input := by
        rw [si,BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show input < 2^64 by omega),
          Nat.mod_eq_of_lt (by omega)]
      intro j
      have short : j.val < 32 := j.isLt
      have flag := covered ⟨input+j.val,by change input+j.val < 96; omega⟩
      change v.watch (BitVec.ofNat 64 ((c.regValue .rsi).toNat+j.val))
      change v.watch (BitVec.ofNat 64 ((s.regValue .rdi).toNat+(input+j.val))) at flag
      rwa [eq,Nat.add_assoc]
    obtain ⟨n,u,run,result,squared,arrived⟩ := fieldSquareRows x w image args v rc ep call machine valid fp src
      ((entered.trans path).trans one) atChild ⟨cp,value⟩ (by simpa only [List.mem_singleton,forall_eq] using inputIn)
      (fun a hit => inside a (hit.elim (nestedRegisterRegion pre.stack di geom.2.1 geom.2.2)
        (nestedSubframe pre.stack sp (by decide))))
    exact ⟨n,u,run,result,squared,by simpa only [retEq,Nat.add_assoc] using arrived⟩

end
end ProvableZdr.Gate.CryptoBridge.P256Body.LoopWalk.DoubleWalk
