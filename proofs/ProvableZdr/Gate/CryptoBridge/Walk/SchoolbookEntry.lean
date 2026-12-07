import ProvableZdr.Gate.CryptoBridge.Walk.P256At
import ProvableZdr.Gate.CryptoBridge.Walk.NestedSaves
import ProvableZdr.Gate.CryptoBridge.Walk.GuardSequence
import P256.Proofs.Field.Schoolbook.Execution

namespace ProvableZdr.Gate.CryptoBridge.P256Body
open Proof Proof.Crypto Spec Spec.Gate Prelude X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open P256.Proofs.Program P256.Proofs.Field P256.Proofs.Field.Schoolbook
attribute [local instance] bodyBindings

private abbrev schoolbookSaves : List StackPush.Site :=
  [⟨0x11c960,0x11c961,.reg 5⟩, ⟨0x11c961,0x11c963,.reg 15⟩,
   ⟨0x11c963,0x11c965,.reg 14⟩, ⟨0x11c965,0x11c967,.reg 13⟩,
   ⟨0x11c967,0x11c969,.reg 12⟩, ⟨0x11c969,0x11c96a,.reg 3⟩]

private theorem schoolbookSaveRows : StackPush.Sequence table schoolbookSaves 0x11c960 0x11c96a := by
  unfold schoolbookSaves
  repeat' apply StackPush.Sequence.cons (StackPush.register rfl rfl rfl)
  exact .stop

theorem schoolbookPrologue {w : Wrapper} (image : (operation w).2.image = .p256) {args : (operation w).1}
    {h e ret state initial f g n m tick s}
    (v : EntryView e.after initial) (rc : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall (operation w).2.image e ret) (machine : MachineReady initial)
    (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (entered : Advances (returnBoundary initial) tick initial s) (pre : SchoolbookPre s (returnBoundary initial))
    (stack : ∀ a, (Stack.region s 136).Contains a → p256Owned w e a)
    (base : P256At image v tick 0x11c960 (fun _ => False)) :
    ∃ t, ExecutionContext s (returnBoundary initial) t ∧ P256At image v (tick+11) 0x11c982 GuardOp.live := by
  let key := p256Key image
  obtain ⟨⟨a,nine,ipA⟩,t,eleven,ready,_,ip,sp,mem,ag⟩ := prologue_correct_branches pre
  have saved := StackPush.Sequence.runWithin key v rc ep call machine valid fp src entered pre.stack
    (fun a ha page => pre.avoids _ (by simp) a ha (.inr page)) stack
    (forWrapper image (fun tbl => StackPush.Sequence tbl schoolbookSaves 0x11c960 0x11c96a) schoolbookSaveRows)
    base (depth := 0) (fun here => by cases Option.some.inj (here.rawAdvances.1.symm.trans entered); simp)
    (Nat.le_refl _) (by decide) (by decide)
  have p7 : P256At image v (tick+7) 0x11c96e (fun _ => False) := saved.1.step key v rc ep call machine valid fp src
    (action := .write (fun _ => False)) (forWrapper image (fun tbl => RegisterEffect.Registered tbl _ _ _) (by check_register_row))
    (fun _ hf => hf)
  have p8 : P256At image v (tick+8) 0x11c972 GuardOp.live := p7.step key v rc ep call machine valid fp src
    (action := .write (fun _ => True)) (forWrapper image (fun tbl => RegisterEffect.Registered tbl _ _ _) (by check_register_row))
    (fun _ _ => trivial)
  have p9 := p8.guardTo key v rc ep call machine valid fp src (op := .branch (.conditional 5) 6 0x20a)
    (forWrapper image (fun tbl => GuardOp.Registered tbl _ _) (GuardOp.register rfl ⟨by decide,by decide⟩ rfl rfl))
    ⟨a,entered.trans nine,ipA⟩
  have p10 : P256At image v (tick+10) 0x11c97c GuardOp.live := p9.step key v rc ep call machine valid fp src
    (action := .write (fun _ => True)) (forWrapper image (fun tbl => RegisterEffect.Registered tbl _ _ _) (by check_register_row))
    (fun _ _ => trivial)
  exact ⟨t,⟨pre,eleven,ready,ip,sp,mem,ag⟩,p10.guardTo key v rc ep call machine valid fp src
    (op := .branch (.conditional 5) 6 0x200)
    (forWrapper image (fun tbl => GuardOp.Registered tbl _ _) (GuardOp.register rfl ⟨by decide,by decide⟩ rfl rfl))
    ⟨t,entered.trans eleven,ip⟩⟩

end ProvableZdr.Gate.CryptoBridge.P256Body
