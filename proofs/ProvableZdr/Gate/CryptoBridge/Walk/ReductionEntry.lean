import ProvableZdr.Gate.CryptoBridge.Walk.FieldBuffers
import ProvableZdr.Gate.CryptoBridge.Walk.NestedSaves
import P256.Proofs.Field.Montgomery.Reduction.Body
import P256.Proofs.Field.Montgomery.Reduction.BodyPre

namespace ProvableZdr.Gate.CryptoBridge.P256Body.FieldWalk
open Proof Proof.Crypto Spec Spec.Gate Prelude X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open P256.Proofs.Program P256.Proofs.Field P256.Proofs.Field.Montgomery.Reduction
attribute [local instance] bodyBindings

private abbrev reductionSaves : List StackPush.Site :=
  [⟨0x113c10,0x113c11,.reg 5⟩,⟨0x113c11,0x113c13,.reg 15⟩,⟨0x113c13,0x113c15,.reg 14⟩,
   ⟨0x113c15,0x113c17,.reg 13⟩,⟨0x113c17,0x113c19,.reg 12⟩,⟨0x113c19,0x113c1a,.reg 3⟩,⟨0x113c1a,0x113c1b,.reg 0⟩]

private theorem reductionSaveRows : StackPush.Sequence table reductionSaves 0x113c10 0x113c1b := by
  unfold reductionSaves
  repeat' apply StackPush.Sequence.cons (StackPush.register rfl rfl rfl)
  exact .stop

private theorem reductionSetup : RegisterEffect.Sequence table 5 0x113c21 (fun _ => False) 0x113c32 carry := by
  apply RegisterEffect.Sequence.cons (target := 0x113c26) (after := fun _ => False) (action := .keep)
    (by check_register_row) (fun _ h => h)
  apply RegisterEffect.Sequence.cons (target := 0x113c29) (after := fun _ => False) (action := .keep)
    (by check_register_row) (fun _ h => h)
  apply RegisterEffect.Sequence.cons (target := 0x113c2c) (after := fun _ => False) (action := .write (fun _ => False))
    (by check_register_row) (fun _ h => h)
  apply RegisterEffect.Sequence.cons (target := 0x113c2f) (after := fun _ => False) (action := .keep)
    (by check_register_row) (fun _ h => h)
  apply RegisterEffect.Sequence.cons (target := 0x113c32) (after := carry) (action := .write carry) _ (fun _ h => h) .stop
  apply RegisterEffect.register rfl rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) _ (fun _ => rfl) rfl
  intro r
  exact ⟨_,rfl,by intro f hf; cases hf; rfl⟩

theorem reductionEntry {w : Wrapper} (image : (operation w).2.image = .p256) {args : (operation w).1}
    {h e ret state initial f g n m tick s t}
    (v : EntryView e.after initial) (rc : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall (operation w).2.image e ret) (machine : MachineReady initial)
    (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (entered : Advances (returnBoundary initial) tick initial s) (pre : BinaryFieldPre s (returnBoundary initial) 0x113c10 56)
    (entry : Entry s t (returnBoundary initial)) (left : v.Covers (registerRegion s .rsi 32))
    (stack : ∀ a, (Stack.region s 56).Contains a → p256Owned w e a)
    (base : P256At image v tick 0x113c10 (fun _ => False)) :
    P256At image v (tick+14) 0x113c32 carry ∧
      Located image v (calleeAddress s .rdx 56) [(4,.scratch),(7,.output),(6,.left),(1,.right)] (tick+14) := by
  let key := p256Key image
  have saved := StackPush.Sequence.runWithin key v rc ep call machine valid fp src entered pre.stack
    (fun a ha page => pre.avoids _ (by simp) a ha (.inr page)) stack
    (forWrapper image (fun tbl => StackPush.Sequence tbl reductionSaves 0x113c10 0x113c1b) reductionSaveRows)
    base (depth := 0) (fun here => by cases Option.some.inj (here.rawAdvances.1.symm.trans entered); simp)
    (Nat.le_refl _) (by decide) (by decide)
  have moved : P256At image v (tick+8) 0x113c1e (fun _ => False) := saved.1.step key v rc ep call machine valid fp src
    (action := .keep) (forWrapper image (fun tbl => RegisterEffect.Registered tbl _ _ _) (by check_register_row)) (fun _ h => h)
  let load : ScalarLoad := ⟨0x113c1e,3,.base 6 .none,64,9⟩
  have loaded := RegisterEffect.AtPC.loadReachedOperand key v rc ep call machine valid fp src load
    (forWrapper image (fun tbl => load.Registered tbl) (by dsimp only [load]; exact ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl)) moved (by
      intro r q k here
      have atLeft := RegisterEffect.AtPC.keepRegister (reg := 6) (value := s.regValue .rsi) src saved.1 moved
        (fun prev => by
          cases Option.some.inj (prev.rawAdvances.1.symm.trans (entered.trans entry.execution))
          exact entry.agrees.read (n := 64) (r := 6) (by simp [prologueComponents,saveFrame]))
        (forWrapper image (fun tbl => ∃ row, tbl.lookup 0x113c1b = some row ∧ ∀ k, Component.reg 6 ∉ (row.effect k).components)
          ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩) here
      have addr : load.addr r = BitVec.setWidth 64 r.GPR[gprIndex 6]+BitVec.ofNat 64 0 := by rfl
      rw [addr,atLeft]
      exact here.regionOperand entered (by omega) (base := s.regValue .rsi) (size := 32)
        (offset := 0) pre.inputBounded pre.inputAllocated left (by decide))
  have setup := RegisterEffect.Sequence.run key v rc ep call machine valid fp src
    (forWrapper image (fun tbl => RegisterEffect.Sequence tbl 5 0x113c21 (fun _ => False) 0x113c32 carry) reductionSetup) loaded
  refine ⟨setup,?_⟩
  have argsPre := body_pre pre entry.agrees entry.rip entry.rsp
  obtain ⟨m,after,_,_,he⟩ := first_setup_exact (returnBoundary initial) pre.outerBoundary t entry.ready
    (programText_slice (programLoaded_codeIn entry.loaded) 0x13c1b _ (by decide) (by decide +kernel))
    ⟨argsPre.rip,argsPre.low 0 (by simp)⟩
  intro pair hp a q k here
  cases Option.some.inj (here.rawAdvances.1.symm.trans ((entered.trans entry.execution).trans after))
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (he.agrees.read (n := 64) (r := 4) (by simp [firstSetupEffect,Effect.components])).trans entry.rsp
  · exact (he.agrees.read (n := 64) (r := 7) (by simp [firstSetupEffect,Effect.components])).trans
      (entry.agrees.read (n := 64) (r := 7) (by simp [prologueComponents,saveFrame]))
  · exact (he.agrees.read (n := 64) (r := 6) (by simp [firstSetupEffect,Effect.components])).trans
      (entry.agrees.read (n := 64) (r := 6) (by simp [prologueComponents,saveFrame]))
  · exact he.writes.1.trans (entry.agrees.read (n := 64) (r := 2) (by simp [prologueComponents,saveFrame]))

end ProvableZdr.Gate.CryptoBridge.P256Body.FieldWalk
