import ProvableZdr.Gate.CryptoBridge.Walk.P256Sec1.NestedPush
import ProvableZdr.Gate.CryptoBridge.Walk.ArithmeticLoad
import ProvableZdr.Gate.CryptoBridge.Walk.NestedStack
import ProvableZdr.Gate.CryptoBridge.Walk.StackRegisterBlock
import P256.Proofs.Sec1.EncodedPoint
import P256.Proofs.Program.ScalarFrame.Memory

namespace ProvableZdr.Gate.CryptoBridge.P256Body.Sec1
open Proof Proof.Crypto Spec Spec.Gate X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open Prelude P256.Proofs.Program P256.Proofs.Sec1
attribute [local instance] bodyBindings

section
variable {h e ret state initial f g n m} {w : Wrapper} {args : (operation w).1}
variable (key : (operation w).2.image ≠ .aesGcm) (v : EntryView e.after initial)
  (rc : Reached installed h e.before) (ep : Endpoint installed h e.before state)
  (call : CryptoCall (operation w).2.image e ret) (machine : MachineReady initial)
  (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
  (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)

include key v rc ep call machine valid fp src in
/-- Apply the shared register-only block at a stack depth measured from a nested CALL. -/
theorem StackAt.deadBlock {j s len pc target depth live}
    (block : RegisterEffect.DeadBlock (keyBodyTable w key) len pc target)
    (start : StackAt (w := w) (key := key) v s j pc live depth) :
    StackAt (w := w) (key := key) v s (j+len) target (fun _ => False) depth := by
  let sp := stackPtr s - BitVec.ofNat 64 depth
  let offset := (stackPtr initial - sp).toNat
  have eq : sp = stackPtr initial - BitVec.ofNat 64 offset := by
    rw [BitVec.eq_sub_iff_add_eq]
    simpa only [offset,BitVec.ofNat_toNat,BitVec.setWidth_eq,BitVec.add_comm sp]
      using BitVec.sub_add_cancel (stackPtr initial) sp
  have start' : StackPush.Located (keyBodyTable w key) (outerFrame w e) _ _ _ _ _ j live pc offset :=
    ⟨start.atPC.paired,fun here => ⟨start.atPC.rip here,(start.position here).trans eq⟩⟩
  have after := block.run key v rc ep call machine valid fp src start'
  exact ⟨⟨after.paired,fun here => (after.position here).1⟩,fun here => (after.position here).2.trans eq.symm⟩

variable {s first bytes} (entered : Advances (returnBoundary initial) first initial s)
  (pre : AffineDecodePre s (returnBoundary initial) bytes)
  (inside : ∀ a, (Stack.region s 3360).Contains a → outerFrame w e a)

private theorem borrow_address {r s : RamState} (sp : stackPtr r = stackPtr s - 760) :
    stackPtr r + 16 = stackPtr s - 744 := by
  exact ScalarFrame.scalar_stack_address sp (by decide) (by decide)

include key v rc ep call machine valid fp src entered pre inside in
theorem StackAt.saveBorrow {j live pc reg} (past : first ≤ j)
    (start : StackAt (w := w) (key := key) v s j pc live 760)
    (row : (ScalarStore.mk pc 5 (.sib 4 none 0 (.d8 16)) 64 (.move (.reg reg))).Registered (keyBodyTable w key))
    (keep : RegisterEffect.PreservesStack (keyBodyTable w key) pc) :
    StackAt (w := w) (key := key) v s (j+1) (pc+5) live 760 := by
  have next := RegisterEffect.AtPC.storeCalleeSlot key v rc ep call machine valid fp src entered past pre.stack inside _
    row rfl start.atPC (offset := 744) (fun here => borrow_address (start.position here))
    (pre.avoids _ (by simp)) (by omega) (by simp) (by simp)
  exact ⟨next,RegisterEffect.AtPC.keepRegister (reg := 4) src start.atPC next start.position keep⟩

include key v rc ep call machine valid fp src entered pre inside in
theorem StackAt.subtractBorrow {j live pc reg} (past : first ≤ j)
    (start : StackAt (w := w) (key := key) v s j pc live 760)
    (row : ArithmeticLoad.Registered (keyBodyTable w key) ⟨pc,5,.sib 4 none 0 (.d8 16),64,reg⟩ .sub)
    (keep : RegisterEffect.PreservesStack (keyBodyTable w key) pc) :
    StackAt (w := w) (key := key) v s (j+1) (pc+5) (fun _ => False) 760 := by
  have after : BodyAt w key v (j+1) (pc+5) (fun _ => False) := by
    apply ArithmeticLoad.step key v rc ep call machine valid fp src row (by intro h; cases h) start.atPC
    intro r p k here
    change MemReadable r (stackPtr r+16) 8 ∧ ∀ i < 8, v.watch (stackPtr r+16+BitVec.ofNat 64 i)
    rw [borrow_address (start.position here)]
    exact calleeSlotOperand v fp src (keyResidentAtEntry w v rc ep call fp) here entered past pre.stack inside
      (offset := 744) (by omega) (by simp)
  exact ⟨after,RegisterEffect.AtPC.keepRegister (reg := 4) src start.atPC after start.position keep⟩

include key v rc ep call machine valid fp src entered pre inside in
theorem StackAt.loadBorrow {j live pc reg len} (past : first ≤ j)
    (start : StackAt (w := w) (key := key) v s j pc live 760)
    (row : (ScalarLoad.mk pc len (.sib 4 none 0 (.d8 16)) 8 reg).Registered (keyBodyTable w key))
    (keep : RegisterEffect.PreservesStack (keyBodyTable w key) pc) :
    StackAt (w := w) (key := key) v s (j+1) (pc+BitVec.ofNat 64 len) live 760 := by
  have next := RegisterEffect.AtPC.loadCalleeSlot key v rc ep call machine valid fp src entered past pre.stack inside _
    row start.atPC (offset := 744) (fun here => borrow_address (start.position here)) (by omega) (by simp)
  exact ⟨next,RegisterEffect.AtPC.keepRegister (reg := 4) src start.atPC next start.position keep⟩

end
end ProvableZdr.Gate.CryptoBridge.P256Body.Sec1
