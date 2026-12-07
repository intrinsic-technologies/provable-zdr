import ProvableZdr.Gate.CryptoBridge.Walk.P256At
import ProvableZdr.Gate.CryptoBridge.Walk.NestedRanges
import ProvableZdr.Gate.CryptoBridge.Walk.NestedSaves
import P256.Proofs.Projective.Multiply.Machine.Loop.Call.Site

set_option autoImplicit false
namespace ProvableZdr.Gate.CryptoBridge.P256Body.LoopWalk

open Proof Proof.Crypto Spec Spec.Gate Prelude X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open P256.Spec.Program P256.Proofs.Program P256.Proofs.Program.ScalarFrame
open P256.Proofs.Projective.Multiply.Machine.Loop
attribute [local instance] bodyBindings

/-- A direct call in the loop pushes its continuation below the 376-byte caller frame. -/
theorem pushCall {w : Wrapper} (image : (operation w).2.image = .p256) {args : (operation w).1}
    {h e ret state initial f g n m start tick s t} (v : EntryView e.after initial)
    (rc : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall (operation w).2.image e ret) (machine : MachineReady initial)
    (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (entry : Advances (returnBoundary initial) start initial s) (past : start ≤ tick)
    (path : Advances (returnBoundary initial) tick initial t)
    (pre : Pre s (returnBoundary initial)) (frame : FrameState s t 96 1400 376)
    (inside : ∀ a, (Stack.region s 1400).Contains a → p256Owned w e a)
    {target : BitVec 64} (site : CallSite target)
    (row : StackPush.Registered table (Extracted.textAddress + BitVec.ofNat 64 site.offset) target (.imm site.returnRip))
    (atCall : P256At image v tick (Extracted.textAddress + BitVec.ofNat 64 site.offset) (fun _ => False)) :
    P256At image v (tick+1) target (fun _ => False) := by
  have pages : (Stack.region s 1400).Avoids Routines.InPageTables :=
    fun a ha hp => pre.avoids _ (by simp) a ha (.inr hp)
  have slot {r p k} (here : KeyReach (keyBodyTable w (p256Key image)) (p256Owned w e)
      (returnBoundary initial) v.watch initial (runnerRAM v) e.after tick r p k) : stackPtr r = stackPtr s-376 := by
    have same := RunResult.outOfFuel.inj (Option.some.inj (here.rawAdvances.1.symm.trans path))
    rw [same]
    exact frame.rsp
  exact (StackPush.pushWithin (p256Key image) v rc ep call machine valid fp src entry pre.stack pages inside
    atCall (depth := 376) (@slot) (forWrapper image (fun b => StackPush.Registered b _ target (.imm site.returnRip)) row)
    past (by decide) (by decide)).1

end ProvableZdr.Gate.CryptoBridge.P256Body.LoopWalk
