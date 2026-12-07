import ProvableZdr.Gate.CryptoBridge.Walk.NestedStack
import ProvableZdr.Gate.CryptoBridge.Walk.P256Sec1.NestedPush
import ProvableZdr.Gate.CryptoBridge.Walk.ScalarDestination

namespace ProvableZdr.Gate.CryptoBridge.P256Body.Sec1
open Proof Proof.Crypto Spec Spec.Gate X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open Prelude P256.Proofs.Program
attribute [local instance] bodyBindings

/-- A MOV to a subregion of the current nested frame. The width and
displacement need no natural-alignment assumption. -/
theorem stackMove {h e ret state initial f g n m j beginTick live s t reserve offset}
    {w : Wrapper} {args : (operation w).1} (key : (operation w).2.image ≠ .aesGcm)
    (v : EntryView e.after initial) (rc : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall (operation w).2.image e ret) (machine : MachineReady initial)
    (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (x : ScalarStore) {value : StoreSource x.bits} (row : x.Registered (keyBodyTable w key)) (move : x.op = .move value)
    (base : BodyAt w key v j x.pc live) (path : Advances (returnBoundary initial) j initial t)
    (entered : Advances (returnBoundary initial) beginTick initial s) (earlier : beginTick ≤ j)
    (stack : Stack.Valid s reserve) (avoids : (Stack.region s reserve).Avoids
      (fun a => P256.Spec.Program.Routines.InProgram a ∨ P256.Spec.Program.Routines.InPageTables a))
    (bounds : ∀ a, (Stack.region s reserve).Contains a → outerFrame w e a)
    (addr : x.addr t = stackPtr s - BitVec.ofNat 64 offset)
    (fit : offset ≤ reserve) (extent : x.bits/8 ≤ offset+8) (positive : 0 < x.bits/8) :
    BodyAt w key v (j+1) (x.pc + BitVec.ofNat 64 x.length) live := by
  apply RegisterEffect.AtPC.storeCalleeSlot key v rc ep call machine valid fp src entered earlier stack bounds
    x row move base _ avoids fit extent positive
  intro r p k here
  cases Option.some.inj (here.rawAdvances.1.symm.trans path)
  exact addr

end ProvableZdr.Gate.CryptoBridge.P256Body.Sec1
