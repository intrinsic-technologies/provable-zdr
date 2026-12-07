import ProvableZdr.Gate.CryptoBridge.Walk.NestedStack
import ProvableZdr.Gate.CryptoBridge.Walk.StackPreservation

namespace ProvableZdr.Gate.CryptoBridge
open Proof Proof.Crypto Spec Spec.Gate Prelude X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open P256.Proofs.Program
attribute [local instance] bodyBindings

/-- A scalar load or store whose evaluated address lies at a fixed offset in
the current callee frame. Each row also preserves the caller's live flags. -/
inductive NestedSlot {text} (table : BodyTable text) (depth reserve : Nat) : BitVec 64 → BitVec 64 → Prop where
  | store (x : ScalarStore) {value} (row : x.Registered table) (move : x.op = .move value)
      (offset : Nat) (fits : offset ≤ reserve) (extent : x.bits/8 ≤ offset+8) (positive : 0 < x.bits/8)
      (address : ∀ r s : RamState, stackPtr r = stackPtr s-BitVec.ofNat 64 depth →
        x.addr r = stackPtr s-BitVec.ofNat 64 offset) :
      NestedSlot table depth reserve x.pc (x.pc+BitVec.ofNat 64 x.length)
  | load (x : ScalarLoad) (row : x.Registered table)
      (offset : Nat) (fits : offset ≤ reserve) (extent : x.bits/8 ≤ offset+8)
      (address : ∀ r s : RamState, stackPtr r = stackPtr s-BitVec.ofNat 64 depth →
        x.addr r = stackPtr s-BitVec.ofNat 64 offset) :
      NestedSlot table depth reserve x.pc (x.pc+BitVec.ofNat 64 x.length)

/-- Successive slot addresses use the same RSP because each registered
instruction's actual effect excludes that register. -/
inductive NestedSlots {text} (table : BodyTable text) (depth reserve : Nat) : Nat → BitVec 64 → BitVec 64 → Prop where
  | done {pc} : NestedSlots table depth reserve 0 pc pc
  | cons {n pc next stop} (row : NestedSlot table depth reserve pc next)
      (kept : RegisterEffect.PreservesStack table pc) (tail : NestedSlots table depth reserve n next stop) :
      NestedSlots table depth reserve (n+1) pc stop

theorem NestedSlots.run {w : Wrapper} (key : (operation w).2.image ≠ .aesGcm) {args : (operation w).1}
    {h e ret state initial f g n m enter tick callee depth reserve len pc stop live}
    (v : EntryView e.after initial) (rc : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall (operation w).2.image e ret) (machine : MachineReady initial)
    (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (path : Advances (returnBoundary initial) enter initial callee) (past : enter ≤ tick)
    (stack : Stack.Valid callee reserve)
    (avoids : (Stack.region callee reserve).Avoids (fun a =>
      P256.Spec.Program.Routines.InProgram a ∨ P256.Spec.Program.Routines.InPageTables a))
    (inside : ∀ a, (Stack.region callee reserve).Contains a →
      w.writeFootprint ((operation w).2.image.output e.after) (stackPtr e.after).toNat (stackPtr e.after).toNat a)
    (rows : NestedSlots (keyBodyTable w key) depth reserve len pc stop) :
    let body := keyBodyTable w key
    let owned := w.writeFootprint ((operation w).2.image.output e.after) (stackPtr e.after).toNat (stackPtr e.after).toNat
    let atPC := RegisterEffect.AtPC body owned (returnBoundary initial) v.watch initial (runnerRAM v) e.after
    let atSP := fun j => ∀ {r p k}, KeyReach body owned (returnBoundary initial) v.watch
      initial (runnerRAM v) e.after j r p k → stackPtr r = stackPtr callee - BitVec.ofNat 64 depth
    atPC tick pc live → atSP tick → atPC (tick+len) stop live ∧ atSP (tick+len) := by
  intro body owned atPC atSP base loc
  induction rows generalizing tick with
  | done => exact ⟨base,@loc⟩
  | @cons count first next last row kept tail ih =>
    have step : atPC (tick+1) next live := by
      cases row with
      | store x reg mv off fits ext pos addr =>
        exact RegisterEffect.AtPC.storeCalleeSlot key v rc ep call machine valid fp src path past stack inside
          x reg mv base (fun here => addr _ _ (loc here)) avoids fits ext pos
      | load x reg off fits ext addr =>
        exact RegisterEffect.AtPC.loadCalleeSlot key v rc ep call machine valid fp src path past stack inside
          x reg base (fun here => addr _ _ (loc here)) fits ext
    have nextSP : atSP (tick+1) := fun here =>
      RegisterEffect.AtPC.keepRegister (reg := 4) src base step (fun h => loc h) kept here
    simpa only [Nat.add_succ,Nat.succ_add] using ih (Nat.le_succ_of_le past) step (@nextSP)

end ProvableZdr.Gate.CryptoBridge
