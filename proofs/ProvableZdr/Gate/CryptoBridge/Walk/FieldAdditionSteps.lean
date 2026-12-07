import ProvableZdr.Gate.CryptoBridge.Walk.FieldAdditionAccess

namespace ProvableZdr.Gate.CryptoBridge.P256Body
open Proof Proof.Crypto Spec Spec.Gate Prelude X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open P256.Proofs.Program P256.Proofs.Field
attribute [local instance] bodyBindings

abbrev fieldCarry (f : StatusFlag) := f = .CF

private abbrev scratchLoad (pc : BitVec 64) (dst : BitVec 5) : ScalarLoad :=
  ⟨pc,4,.sib 4 none 0 .none,64,dst⟩

private abbrev scratchStore (pc : BitVec 64) (src : BitVec 5) : ScalarStore :=
  ⟨pc,4,.sib 4 none 0 .none,64,.move (.reg src)⟩

/-- The only memory operands between the limb sum and epilogue are the scratch
word at RSP and the four result words addressed from the original RDI. -/
inductive FieldAddStep : BitVec 64 → BitVec 64 → Prop where
  | reg {pc target} {act : RegisterEffect.FlagResult} (row : RegisterEffect.Registered table pc target act)
      (supplies : act.supplies fieldCarry fieldCarry) : FieldAddStep pc target
  | carry {pc target} {act : RegisterEffect.FlagResult} (eff : Bool → RamState → Effect)
      (row : StackRow.Matched table pc (fun r => r.RIP = pc) (fun k => k.RIP = pc)
        (fun r => eff (StatusFlags.ofRFLAGS r.RFLAGS).CF (RegisterEffect.registers r))
        (fun k => eff (StatusFlags.ofRFLAGS k.RFLAGS).CF (RegisterEffect.registers k)))
      (supplies : act.supplies fieldCarry fieldCarry) (ip : ∀ b s, (eff b s).rip = target)
      (flags : ∀ b s, act.checked (eff b s)) (writes : ∀ b s, (eff b s).writes.all RegisterEffect.fullRegister = true) :
      FieldAddStep pc target
  | save {pc src} (row : (scratchStore pc src).Registered table) : FieldAddStep pc (pc+4)
  | sub {pc dst} (row : ArithmeticLoad.Registered table (scratchLoad pc dst) .sub) : FieldAddStep pc (pc+4)
  | load {pc dst} (row : (scratchLoad pc dst).Registered table) : FieldAddStep pc (pc+4)
  | output (x : ScalarStore) {src} (row : x.Registered table) (move : x.op = .move (.reg src))
      (wide : x.bits = 64) (offset : Nat) (fits : offset+8 ≤ 32)
      (addr : ∀ r : RamState, x.addr r = r.regValue .rdi + BitVec.ofNat 64 offset) :
      FieldAddStep x.pc (x.pc + BitVec.ofNat 64 x.length)

inductive FieldAddBlock : Nat → BitVec 64 → BitVec 64 → Prop where
  | done {pc} : FieldAddBlock 0 pc pc
  | cons {pc middle stop n} (step : FieldAddStep pc middle)
      (kept : ∃ row, table.lookup pc.toNat = some row ∧ ∀ k, Component.reg 4 ∉ (row.effect k).components ∧
        Component.reg 7 ∉ (row.effect k).components)
      (rest : FieldAddBlock n middle stop) : FieldAddBlock (n+1) pc stop

section
variable {w : Wrapper} (image : (operation w).2.image = .p256) {args : (operation w).1}
    {h e ret state initial f g n m enter s}
    (v : EntryView e.after initial) (rc : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall (operation w).2.image e ret) (machine : MachineReady initial)
    (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (path : Advances (returnBoundary initial) enter initial s) (pre : BinaryFieldPre s (returnBoundary initial) 0x113e10 16)
    (inside : ∀ a, (registerRegion s .rdi 32).Contains a ∨ (Stack.region s 16).Contains a → p256Owned w e a)

include rc ep call machine valid fp src path pre inside in
theorem FieldAddStep.run {tick pc target} (step : FieldAddStep pc target) (past : enter ≤ tick)
    (base : P256At image v tick pc fieldCarry) (orig : AddAddresses image v s tick) :
    P256At image v (tick+1) target fieldCarry := by
  let key := p256Key image
  have stack : ∀ a, (Stack.region s 16).Contains a → p256Owned w e a := fun a h => inside a (.inr h)
  cases step with
  | reg row supplies =>
    exact base.step key v rc ep call machine valid fp src
      (forWrapper image (fun b => RegisterEffect.Registered b _ _ _) row) supplies
  | carry eff row supplies ip flags writes =>
    exact base.carryStep key v rc ep call machine valid fp src eff _
      (forWrapper image (fun b => StackRow.Matched b _ _ _ _ _) row) rfl supplies ip flags writes
  | @save pc srcReg row =>
    apply RegisterEffect.AtPC.storeCalleeSlot key v rc ep call machine valid fp src path past pre.stack stack (scratchStore pc srcReg)
      (forWrapper image (fun b => ScalarStore.Registered b (scratchStore pc srcReg)) row) rfl base _
      (pre.avoids _ (by simp)) (offset := 16) (by decide) (by simp [scratchStore])
      (by simp [scratchStore])
    intro r p k here
    exact (BitVec.add_zero (stackPtr r)).trans (orig.values here).1
  | @sub pc dst row =>
    apply ArithmeticLoad.step key v rc ep call machine valid fp src
      (forWrapper image (fun b => ArithmeticLoad.Registered b _ .sub) row) (by decide) base
    intro r p k here
    have operand := calleeSlotOperand v fp src (keyResidentAtEntry w v rc ep call fp) here path past pre.stack stack
      (offset := 16) (size := 8) (by decide) (by decide)
    have addr : (scratchLoad pc dst).addr r = stackPtr s - 16 :=
      (BitVec.add_zero (stackPtr r)).trans (orig.values here).1
    rw [addr]
    exact operand
  | @load pc dst row =>
    apply RegisterEffect.AtPC.loadCalleeSlot key v rc ep call machine valid fp src path past pre.stack stack (scratchLoad pc dst)
      (forWrapper image (fun b => ScalarLoad.Registered b (scratchLoad pc dst)) row) base _ (offset := 16) (by decide) (by simp [scratchLoad])
    intro r p k here
    exact (BitVec.add_zero (stackPtr r)).trans (orig.values here).1
  | output x row mv wide off fits addr =>
    exact fieldOutputStore image v rc ep call machine valid fp src path past pre orig
      (fun a h => inside a (.inl h)) x row mv wide off fits addr base

include rc ep call machine valid fp src path pre inside in
theorem FieldAddBlock.run {tick len pc stop} (block : FieldAddBlock len pc stop) (past : enter ≤ tick)
    (base : P256At image v tick pc fieldCarry) (orig : AddAddresses image v s tick) :
    P256At image v (tick+len) stop fieldCarry ∧ AddAddresses image v s (tick+len) := by
  induction block generalizing tick with
  | done => exact ⟨base,orig⟩
  | cons one kept _ tail =>
    have mid := one.run image v rc ep call machine valid fp src path pre inside past base orig
    simpa only [Nat.add_succ, Nat.succ_add] using tail (Nat.le_succ_of_le past) mid (orig.next src base mid kept)

end
end ProvableZdr.Gate.CryptoBridge.P256Body
