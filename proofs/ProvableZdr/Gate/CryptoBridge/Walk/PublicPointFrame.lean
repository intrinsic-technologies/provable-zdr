import ProvableZdr.Gate.CryptoBridge.Walk.PublicPointCall
import ProvableZdr.Gate.CryptoBridge.Walk.NestedSaves
import P256.Proofs.Projective.Multiply.Machine.Basepoint.Prologue

namespace ProvableZdr.Gate.CryptoBridge.P256Body
open Proof Proof.Crypto Spec Spec.Gate Prelude X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open P256.Proofs.Program
attribute [local instance] bodyBindings

private def pointSaves : List StackPush.Site :=
  [⟨0x10e6f0,0x10e6f1,.reg 5⟩, ⟨0x10e6f1,0x10e6f3,.reg 15⟩,
   ⟨0x10e6f3,0x10e6f5,.reg 14⟩, ⟨0x10e6f5,0x10e6f7,.reg 13⟩,
   ⟨0x10e6f7,0x10e6f9,.reg 12⟩, ⟨0x10e6f9,0x10e6fa,.reg 3⟩]

private theorem pointSaveRows : StackPush.Sequence table pointSaves 0x10e6f0 0x10e6fa := by
  unfold pointSaves
  repeat' apply StackPush.Sequence.cons (StackPush.register rfl rfl rfl)
  exact .stop

/-- Enter the public-point routine's 1,944-byte frame at any nested call depth. -/
theorem publicPointFrame {w : Wrapper} (image : (operation w).2.image = .p256) {args : (operation w).1}
    {h e ret state initial f g n m tick s}
    (v : EntryView e.after initial) (rc : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall (operation w).2.image e ret) (machine : MachineReady initial)
    (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (path : Advances (returnBoundary initial) tick initial s)
    (base : P256At image v tick 0x10e6f0 (fun _ => False))
    (pre : CalleePre s (returnBoundary initial) 0x10e6f0 32 65 3352)
    (contained : ∀ a, (Stack.region s 3352).Contains a → p256Owned w e a) :
    ∃ t, Advances (returnBoundary initial) 7 s t ∧
      ScalarFrame.FrameState s t 65 3352 1944 ∧ t.RIP = 0x10e701 ∧ t.external = saveMemory s ∧
      AgreesExcept (saveFrame s ++ [.flags]) s t ∧ P256At image v (tick+7) 0x10e701 (fun _ => False) := by
  let key := p256Key image
  have orig {r p k} (here : KeyReach (keyBodyTable w key) (p256Owned w e) (returnBoundary initial) v.watch
      initial (runnerRAM v) e.after tick r p k) : stackPtr r = stackPtr s - BitVec.ofNat 64 0 := by
    cases Option.some.inj (here.rawAdvances.1.symm.trans path)
    simp
  have code := forWrapper (key := key) image (fun b => StackPush.Sequence b pointSaves 0x10e6f0 0x10e6fa) pointSaveRows
  have pages : (Stack.region s 3352).Avoids P256.Spec.Program.Routines.InPageTables :=
    fun a ha hp => pre.avoids _ (by simp) a ha (.inr hp)
  obtain ⟨saved,_⟩ := code.runWithin key v rc ep call machine valid fp src path pre.stack pages contained base
    (depth := 0) (@orig) (Nat.le_refl _) (by decide) (by decide)
  have allocated : P256At image v (tick+7) 0x10e701 (fun _ => False) :=
    saved.step key v rc ep call machine valid fp src
      (forWrapper image (fun b => RegisterEffect.Registered b _ _ (.write (fun _ => True))) (by check_register_row))
      (fun _ _ => trivial)
  obtain ⟨t,raw,st,ip,mem,ag⟩ := P256.Proofs.Projective.Multiply.Machine.Basepoint.frame_entry pre
  exact ⟨t,raw,st,ip,mem,ag,allocated⟩

end ProvableZdr.Gate.CryptoBridge.P256Body
