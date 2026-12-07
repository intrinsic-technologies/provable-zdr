import ProvableZdr.Gate.CryptoBridge.Walk.ProjectiveLoop.Blocks
import ProvableZdr.Gate.CryptoBridge.Walk.NestedSaves
import ProvableZdr.Gate.CryptoBridge.Walk.NestedRanges

set_option autoImplicit false
namespace ProvableZdr.Gate.CryptoBridge.P256Body.LoopWalk.DoubleWalk
open Proof Proof.Crypto Spec Spec.Gate Prelude X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open P256.Spec.Program P256.Proofs.Program P256.Proofs.Program.ScalarFrame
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

include rc ep call machine valid fp src entered pre inside in
theorem pushAt {tick t target off}
    (path : Advances (returnBoundary initial) tick s t) (frame : FrameState s t 96 1016 728)
    (row : StackPush.Registered table (Extracted.textAddress+BitVec.ofNat 64 off) target
      (.imm (Extracted.textAddress+BitVec.ofNat 64 off+5)))
    (atCall : P256At image v (first+tick) (Extracted.textAddress+BitVec.ofNat 64 off) (fun _ => False)) : P256At image v (first+tick+1) target (fun _ => False) := by
  let key := p256Key image
  apply (StackPush.pushWithin key v rc ep call machine valid fp src entered pre.stack
    (fun a ha hp => pre.avoids _ (by simp) a ha (.inr hp)) inside atCall (depth := 728) ?_
    (forWrapper image (fun tbl => StackPush.Registered tbl _ target _) row) (by omega) (by decide) (by decide)).1
  intro r p k here
  cases Option.some.inj (here.rawAdvances.1.symm.trans (entered.trans path))
  exact frame.rsp

end
end ProvableZdr.Gate.CryptoBridge.P256Body.LoopWalk.DoubleWalk
