import ProvableZdr.Gate.CryptoBridge.Walk.P256At
import ProvableZdr.Gate.CryptoBridge.Walk.NestedSaves
import P256.Proofs.Projective.Double.Prologue

namespace ProvableZdr.Gate.CryptoBridge.P256Body.LoopWalk.DoubleWalk
open Proof Proof.Crypto Spec Spec.Gate Prelude X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open P256.Proofs.Program
attribute [local instance] bodyBindings

private def doubleSaves : List StackPush.Site :=
  [⟨0x105d80,0x105d81,.reg 5⟩, ⟨0x105d81,0x105d83,.reg 15⟩,
   ⟨0x105d83,0x105d85,.reg 14⟩, ⟨0x105d85,0x105d87,.reg 13⟩,
   ⟨0x105d87,0x105d89,.reg 12⟩, ⟨0x105d89,0x105d8a,.reg 3⟩]

private theorem doubleSaveRows : StackPush.Sequence table doubleSaves 0x105d80 0x105d8a := by
  unfold doubleSaves
  repeat' apply StackPush.Sequence.cons (StackPush.register rfl rfl rfl)
  exact .stop

/-- Pair the six register saves and the 328-byte allocation at the loop entry. -/
theorem prologue {w : Wrapper} (image : (operation w).2.image = .p256) {args : (operation w).1}
    {h e ret state initial f g n m tick s}
    (v : EntryView e.after initial) (rc : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall (operation w).2.image e ret) (machine : MachineReady initial)
    (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (path : Advances (returnBoundary initial) tick initial s)
    (base : P256At image v tick 0x105d80 (fun _ => False))
    (pre : CalleePre s (returnBoundary initial) 0x105d80 0 96 1016 .rdi)
    (contained : ∀ a, (Stack.region s 1016).Contains a → p256Owned w e a) :
    ∃ t, Advances (returnBoundary initial) 7 s t ∧
      ScalarFrame.FrameState s t 96 1016 728 ∧ t.RIP = 0x105d91 ∧ t.external = saveMemory s ∧
      AgreesExcept (saveFrame s ++ [.flags]) s t ∧ P256At image v (tick+7) 0x105d91 (fun _ => False) := by
  let key := p256Key image
  have orig {r p k} (here : KeyReach (keyBodyTable w key) (p256Owned w e) (returnBoundary initial) v.watch
      initial (runnerRAM v) e.after tick r p k) : stackPtr r = stackPtr s - BitVec.ofNat 64 0 := by
    cases Option.some.inj (here.rawAdvances.1.symm.trans path)
    simp
  have code := forWrapper (key := key) image (fun b => StackPush.Sequence b doubleSaves 0x105d80 0x105d8a) doubleSaveRows
  have pages : (Stack.region s 1016).Avoids P256.Spec.Program.Routines.InPageTables :=
    fun a ha hp => pre.avoids _ (by simp) a ha (.inr hp)
  obtain ⟨saved,_⟩ := code.runWithin key v rc ep call machine valid fp src path pre.stack pages contained base
    (depth := 0) (@orig) (Nat.le_refl _) (by decide) (by decide)
  have allocated : P256At image v (tick+7) 0x105d91 (fun _ => False) :=
    saved.step key v rc ep call machine valid fp src
      (forWrapper image (fun b => RegisterEffect.Registered b _ _ (.write (fun _ => True))) (by check_register_row))
      (fun _ _ => trivial)
  obtain ⟨t,raw,st,ip,mem,ag⟩ := P256.Proofs.Projective.Double.frame_entry pre
  exact ⟨t,raw,st,ip,mem,ag,allocated⟩

end ProvableZdr.Gate.CryptoBridge.P256Body.LoopWalk.DoubleWalk
