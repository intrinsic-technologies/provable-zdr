import ProvableZdr.Gate.CryptoBridge.Walk.NestedChoice
import P256.Proofs.Field.Inverse.Tail.Choice

namespace ProvableZdr.Gate.CryptoBridge.P256Body.InverseWalk
open Proof Proof.Crypto Spec Spec.Gate Prelude X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open P256.Proofs.Program P256.Proofs.Field.Inverse Sec1
attribute [local instance] bodyBindings

theorem choice {w : Wrapper} (image : (operation w).2.image = .p256) {args : (operation w).1}
    {h e ret state initial f g n m first j s t live}
    (v : EntryView e.after initial) (rc : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall (operation w).2.image e ret) (machine : MachineReady initial)
    (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (entered : Advances (returnBoundary initial) first initial s) (past : first ≤ j)
    (toT : Advances (returnBoundary initial) j initial t) (pre : Pre s (returnBoundary initial))
    (inside : ∀ a, (Stack.region s 880).Contains a → p256Owned w e a)
    (frame : FrameState s t) (ip : t.RIP = 0x11414f)
    (base : P256At image v j 0x11414f live) :
    P256At image v (j+6) 0x114154 (fun _ => False) := by
  exact nestedChoice (pc := 0x11414f) (depth := 168) image v rc ep call machine valid fp src entered past toT
    pre inside frame.rsp (by decide) (by decide) (by decide)
    (StackPush.register rfl rfl rfl) (choice_stage_exact pre frame ip).1 base

end ProvableZdr.Gate.CryptoBridge.P256Body.InverseWalk
