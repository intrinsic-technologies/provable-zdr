import ProvableZdr.Gate.CryptoBridge.Walk.P256At
import ProvableZdr.Gate.CryptoBridge.Walk.ScalarOrderSites
import ProvableZdr.Gate.CryptoBridge.Walk.StackStore

namespace ProvableZdr.Gate.CryptoBridge.P256Body
open Proof Proof.Crypto Spec Spec.Gate Prelude X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open P256.Proofs.Program
attribute [local instance] bodyBindings

section
variable {w : Wrapper} (image : (operation w).2.image = .p256) {args : (operation w).1}
variable {h e ret state initial f g n m}
variable (v : EntryView e.after initial) (rc : Reached installed h e.before) (ep : Endpoint installed h e.before state)
  (call : CryptoCall (operation w).2.image e ret) (machine : MachineReady initial)
  (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
  (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)

private abbrev orderAt (tick : Nat) (pc : BitVec 64) (depth : Nat) (live : StatusFlag → Prop) :=
  StackPush.Located (keyBodyTable w (p256Key image)) (p256Owned w e) (returnBoundary initial) v.watch
    initial (runnerRAM v) e.after tick live pc depth

include rc ep call machine valid fp src in
private theorem orderStore {pc reg tick depth} (base : orderAt image v tick pc depth (fun _ => False))
    (row : (orderBorrowStore pc reg).Registered (keyBodyTable w (p256Key image)))
    (kept : RegisterEffect.PreservesStack (keyBodyTable w (p256Key image)) pc)
    (pages : (Stack.region initial w.stackBudget).Avoids P256.Spec.Program.Routines.InPageTables)
    (fits : depth ≤ w.stackBudget) (aligned : depth % 8 = 0) (room : 8 ≤ depth := by decide) :
    orderAt image v (tick+1) (pc+4) depth (fun _ => False) := by
  have atPC : P256At image v tick pc (fun _ => False) := ⟨base.paired,fun here => (base.position here).1⟩
  apply RegisterEffect.AtPC.withStack src base _ kept
  apply RegisterEffect.AtPC.stackMoveAtReached (p256Key image) v rc ep call machine valid fp src
    (orderBorrowStore pc reg) atPC row rfl rfl (offset := depth) _ pages fits aligned room
  intro r p k here
  exact (BitVec.add_zero (stackPtr r)).trans (base.position here).2

include rc ep call machine valid fp src in
/-- The two scalar wrappers compare their four input limbs to the same curve
order. Each scratch read and write touches the word at the current RSP. -/
theorem scalarOrder {pc tick depth} (site : pc = 0x101b01 ∨ pc = 0x101e54)
    (base : orderAt image v tick pc depth GuardOp.live)
    (pages : (Stack.region initial w.stackBudget).Avoids P256.Spec.Program.Routines.InPageTables)
    (fits : depth ≤ w.stackBudget) (aligned : depth % 8 = 0) (room : 8 ≤ depth := by decide) :
    P256At image v (tick+42) (pc+0x9f) := by
  let key := p256Key image
  have rows := forWrapper (key := key) image (fun t => ScalarOrderSites t pc) (scalarOrderSites site)
  have low := RegisterEffect.DeadBlock.run (tick := tick+0) key v rc ep call machine valid fp src rows.low base
  have savedLow := orderStore image v rc ep call machine valid fp src low rows.saveLow.1 rows.saveLow.2 pages fits aligned room
  have clear := RegisterEffect.DeadBlock.run (tick := tick+7) key v rc ep call machine valid fp src rows.clear
    (by simp only [BitVec.add_assoc] at savedLow; exact savedLow)
  have subSecond := StackSubtract.atDepth key v rc ep call machine valid fp src clear rows.subtractSecond (by decide) fits
  have second := RegisterEffect.DeadBlock.run (tick := tick+11) key v rc ep call machine valid fp src rows.second
    (by simp only [BitVec.add_assoc] at subSecond; exact subSecond)
  have savedSecond := orderStore image v rc ep call machine valid fp src second rows.saveSecond.1 rows.saveSecond.2 pages fits aligned room
  have loadSecond := RegisterEffect.AtPC.stackLoadAtDepth key v rc ep call machine valid fp src
    (orderBorrowLoad (pc+0x4e) 64 2) rows.loadSecond
    (by simp only [BitVec.add_assoc] at savedSecond; exact savedSecond) (displacement := 0) (offset := depth)
    (fun _ => rfl) rfl (by simp only [orderBorrowLoad]; decide) fits (by simp only [orderBorrowLoad]; omega)
  have third := RegisterEffect.DeadBlock.run (tick := tick+21) key v rc ep call machine valid fp src rows.third
    (by simp only [orderBorrowLoad, BitVec.add_assoc] at loadSecond; exact loadSecond)
  have savedThird := orderStore image v rc ep call machine valid fp src third rows.saveThird.1 rows.saveThird.2 pages fits aligned room
  have subHigh := StackSubtract.atDepth key v rc ep call machine valid fp src
    (by simp only [BitVec.add_assoc] at savedThird; exact savedThird) rows.subtractHigh (by decide) fits
  have high := RegisterEffect.DeadBlock.run (tick := tick+30) key v rc ep call machine valid fp src rows.high
    (by simp only [BitVec.add_assoc] at subHigh; exact subHigh)
  have savedHigh := orderStore image v rc ep call machine valid fp src high rows.saveHigh.1 rows.saveHigh.2 pages fits aligned room
  have loadHigh := RegisterEffect.AtPC.stackLoadAtDepth key v rc ep call machine valid fp src
    (orderBorrowLoad (pc+0x96) 8 0) rows.loadHigh
    (by simp only [BitVec.add_assoc] at savedHigh; exact savedHigh) (displacement := 0) (offset := depth)
    (fun _ => rfl) rfl (by simp only [orderBorrowLoad]; decide) fits (by simp only [orderBorrowLoad]; omega)
  have loaded : orderAt image v (tick+40) (pc+0x9a) depth (fun _ => False) := by
    simp only [orderBorrowLoad, BitVec.add_assoc] at loadHigh; exact loadHigh
  have atMask : P256At image v (tick+40) (pc+0x9a) (fun _ => False) :=
    ⟨loaded.paired,fun here => (loaded.position here).1⟩
  have maskRow : P256At image v (tick+41) (pc+0x9c) :=
    atMask.step key v rc ep call machine valid fp src rows.mask (fun _ h => h)
  exact maskRow.step key v rc ep call machine valid fp src rows.result (fun _ h => h)

end
end ProvableZdr.Gate.CryptoBridge.P256Body
