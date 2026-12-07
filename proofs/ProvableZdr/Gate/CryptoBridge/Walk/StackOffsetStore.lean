import ProvableZdr.Gate.CryptoBridge.Walk.StackStore
import ProvableZdr.Gate.CryptoBridge.Walk.StackPreservation

namespace ProvableZdr.Gate.CryptoBridge.RegisterEffect.AtPC
open Proof Proof.Crypto Spec Spec.Gate X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
attribute [local instance] bodyBindings

/-- Pair a measured eight-byte store at a displacement from the current RSP.
The same stack-depth invariant holds after its physical write. -/
theorem stackMoveAtDepth {h e ret state initial f g n m tick live offset depth displacement} {w : Wrapper} {args : (operation w).1}
    (key : (operation w).2.image ≠ .aesGcm) (v : EntryView e.after initial)
    (rc : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall (operation w).2.image e ret) (machine : MachineReady initial)
    (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (x : ScalarStore) (row : x.Registered (keyBodyTable w key))
    (start : StackPush.Located (keyBodyTable w key) (w.writeFootprint ((operation w).2.image.output e.after)
      (stackPtr e.after).toNat (stackPtr e.after).toNat) (returnBoundary initial) v.watch initial (runnerRAM v)
      e.after tick live x.pc depth)
    (address : ∀ s : RamState, x.addr s = stackPtr s + BitVec.ofNat 64 displacement)
    (slot : depth = offset + displacement) (bits : x.bits = 64) {val} (move : x.op = .move val)
    (kept : PreservesStack (keyBodyTable w key) x.pc)
    (pages : (Prelude.Stack.region initial w.stackBudget).Avoids P256.Spec.Program.Routines.InPageTables)
    (fits : offset ≤ w.stackBudget) (aligned : offset % 8 = 0) (room : 8 ≤ offset := by first | decide | omega) :
    StackPush.Located (keyBodyTable w key) (w.writeFootprint ((operation w).2.image.output e.after)
      (stackPtr e.after).toNat (stackPtr e.after).toNat) (returnBoundary initial) v.watch initial (runnerRAM v)
      e.after (tick+1) live (x.pc + BitVec.ofNat 64 x.length) depth := by
  apply withStack src start _ kept
  refine stackMoveAtReached key v rc ep call machine valid fp src x
    ⟨start.paired,fun here => (start.position here).1⟩ row bits move ?_ pages fits aligned room
  intro r p k here
  rw [address,(start.position here).2,slot,BitVec.ofNat_add,← BitVec.sub_sub]
  exact BitVec.sub_add_cancel _ _

end ProvableZdr.Gate.CryptoBridge.RegisterEffect.AtPC
