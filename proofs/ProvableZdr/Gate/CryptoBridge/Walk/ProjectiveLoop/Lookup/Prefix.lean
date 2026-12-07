import ProvableZdr.Gate.CryptoBridge.Walk.P256At
import ProvableZdr.Gate.CryptoBridge.Walk.NestedSaves
import P256.Proofs.Projective.Multiply.Machine.Lookup.Prologue.Result
import ProvableZdr.Gate.CryptoBridge.Walk.ProjectiveLoop.Blocks
import ProvableZdr.Gate.CryptoBridge.Walk.ProjectiveLoop.Copies

namespace ProvableZdr.Gate.CryptoBridge.P256Body.LoopWalk.LookupWalk
open Proof Proof.Crypto Spec Spec.Gate Prelude X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open P256.Proofs.Program P256.Proofs.Projective.Multiply.Machine.Lookup Sec1
open scoped StackBlock
attribute [local instance] bodyBindings

private def saves : List StackPush.Site :=
  [⟨0x1044a0,0x1044a1,.reg 5⟩, ⟨0x1044a1,0x1044a3,.reg 15⟩,
   ⟨0x1044a3,0x1044a5,.reg 14⟩, ⟨0x1044a5,0x1044a7,.reg 13⟩,
   ⟨0x1044a7,0x1044a9,.reg 12⟩, ⟨0x1044a9,0x1044aa,.reg 3⟩]

private theorem saveRows : StackPush.Sequence table saves 0x1044a0 0x1044aa := by
  unfold saves
  repeat' apply StackPush.Sequence.cons (StackPush.register rfl rfl rfl)
  exact .stop

private theorem setup : StackBlock table 360 496 6 0x1044b1 0x1044d0 := by
  stack_reg 0x1044b4
  stack_store ⟨0x1044b4,8,.sib 4 none 0 (.d32 208),64,.move (.reg 7)⟩ at 208
  stack_reg 0x1044c1
  stack_reg 0x1044c6
  stack_reg 0x1044c9
  stack_reg 0x1044d0
  exact .stop

private theorem magnitude : StackBlock table 360 496 7 0x1044d3 0x1044ed := by
  stack_reg 0x1044db
  stack_store ⟨0x1044db,4,.sib 4 none 0 (.d8 12),32,.move (.reg 2)⟩ at 12
  stack_reg 0x1044e1
  stack_reg 0x1044e4
  stack_reg 0x1044e7
  stack_reg 0x1044ea
  stack_reg 0x1044ed
  exact .stop

/-- Install the identity accumulator and compute the signed digit's magnitude. -/
theorem prefixRows {w : Wrapper} (image : (operation w).2.image = .p256) {args : (operation w).1}
    {h e ret state initial f g n m tick s}
    (v : EntryView e.after initial) (rc : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall (operation w).2.image e ret) (machine : MachineReady initial)
    (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (path : Advances (returnBoundary initial) tick initial s)
    (base : P256At image v tick 0x1044a0 (fun _ => False))
    (pre : CalleePre s (returnBoundary initial) 0x1044a0 768 96 496)
    (contained : ∀ a, (Stack.region s 496).Contains a → p256Owned w e a) :
    P256At image v (tick+32) 0x1044ed (fun _ => False) := by
  let key := p256Key image
  have orig {r p k} (here : KeyReach (keyBodyTable w key) (p256Owned w e) (returnBoundary initial) v.watch
      initial (runnerRAM v) e.after tick r p k) : stackPtr r = stackPtr s - BitVec.ofNat 64 0 := by
    cases Option.some.inj (here.rawAdvances.1.symm.trans path)
    simp
  have code := forWrapper (key := key) image (fun b => StackPush.Sequence b saves 0x1044a0 0x1044aa) saveRows
  have pages : (Stack.region s 496).Avoids P256.Spec.Program.Routines.InPageTables :=
    fun a ha hp => pre.avoids _ (by simp) a ha (.inr hp)
  obtain ⟨saved,_⟩ := code.runWithin key v rc ep call machine valid fp src path pre.stack pages contained base
    (depth := 0) (@orig) (Nat.le_refl _) (by decide) (by decide)
  have allocated : P256At image v (tick+7) 0x1044b1 (fun _ => False) :=
    saved.step key v rc ep call machine valid fp src
      (forWrapper image (fun b => RegisterEffect.Registered b _ _ (.write (fun _ => True))) (by check_register_row))
      (fun _ _ => trivial)
  obtain ⟨a,seven,frame,ip,_,_⟩ := frame_entry pre
  have p13 := calleeBlock (tick := tick+7) image v rc ep call machine valid fp src path pre contained
    (by decide) (by decide) (by omega) (path.trans seven) frame setup allocated
  obtain ⟨⟨t,thirteen,ip,ready,si,di⟩,u,twentyFive,saved⟩ := Initialization.initialize_marked pre
  have p25 := copyPointAt image v rc ep call machine valid fp src (path.trans thirteen) pre.outerBoundary
    (off := 0x44d0) ⟨_,rfl,rfl,rfl,rfl⟩ (by decide) ip p13 ready
    (by rw [si]; exact identityWatched image v valid fp)
    (by intro j hj; rw [di]; exact contained _ (ScalarFrame.stack_contains pre (by decide) (by decide) ⟨j,hj,rfl⟩))
  exact calleeBlock (tick := tick+25) image v rc ep call machine valid fp src path pre contained
    (by decide) (by decide) (by omega) (path.trans twentyFive) saved.toFrameState magnitude p25

end ProvableZdr.Gate.CryptoBridge.P256Body.LoopWalk.LookupWalk
