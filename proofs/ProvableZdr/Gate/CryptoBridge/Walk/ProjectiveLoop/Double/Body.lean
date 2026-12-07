import ProvableZdr.Gate.CryptoBridge.Walk.ProjectiveLoop.Double.Fields
import ProvableZdr.Gate.CryptoBridge.Walk.ProjectiveLoop.Double.Segments

set_option autoImplicit false
namespace ProvableZdr.Gate.CryptoBridge.P256Body.LoopWalk.DoubleWalk
open Proof Proof.Crypto Spec Spec.Gate Prelude X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open P256.Spec.Program P256.Proofs.Program P256.Proofs.Program.ScalarFrame P256.Proofs.Projective.Double
attribute [local instance] bodyBindings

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
    (dest : ∀ a, (registerRegion s .rdi 96).Contains a → p256Owned w e a)
    (multiply : Sec1.FieldMultiplyRows)

include rc ep call machine valid fp src entered pre inside covered dest multiply in
theorem bodySteps : BodySteps s s (returnBoundary initial) (fun n pc => P256At image v (first+n) pc (fun _ => False)) where
  regular := by
    intro tick off n stop t mem path frame bx base
    cases spanRows mem with
    | frame block =>
      have next := (Sec1.StackBlock.runWithin (p256Key image) v rc ep call machine valid fp src entered pre.stack inside
        (pre.avoids _ (by simp)) (by decide) (by decide)
        (forWrapper image (fun b => Sec1.StackBlock b 728 1016 n _ _) block) (Nat.le_add_right first tick)
        ⟨base,fun here => by
          cases Option.some.inj (here.rawAdvances.1.symm.trans (entered.trans path))
          exact frame.rsp⟩).atPC
      simpa only [Nat.add_assoc] using next
    | point ext block =>
      have next := runPointBlock image v rc ep call machine valid fp src entered pre inside covered dest block (Nat.le_add_right _ _)
        base (by
          intro r p k here
          cases Option.some.inj (here.rawAdvances.1.symm.trans (entered.trans path))
          exact ⟨frame.rsp,bx ext⟩)
      simpa only [Nat.add_assoc] using next
  binary := by
    intro tick target reserve op x y t kind site mem path frame base
    exact binaryField image v rc ep call machine valid fp src entered pre inside multiply kind site mem path frame base
  double := by
    intro tick off x t layout mem path frame base c one effect sp si di cp value
    exact doubleField image v rc ep call machine valid fp src entered pre inside layout mem path frame base one effect sp si di cp value

end
end ProvableZdr.Gate.CryptoBridge.P256Body.LoopWalk.DoubleWalk
