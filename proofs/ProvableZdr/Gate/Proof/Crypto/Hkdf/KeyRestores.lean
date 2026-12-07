import ProvableZdr.Gate.Proof.Crypto.Hkdf.KeySaves
import ProvableZdr.Gate.CryptoBridge.Walk.StackPop
import ProvableZdr.Gate.CryptoBridge.Walk.RegisterEffect
import Hkdf.Proofs.Common.CallFrame.Stack

namespace ProvableZdr.Gate.Proof.Crypto.HkdfRows
open Prelude X86 X86.Machine X86.UserProcess X86Proofs CryptoBridge LinuxUser LinuxUserProofs
open Hkdf.Proofs Hkdf.Spec.Program Spec Spec.Gate
attribute [local instance] bodyBindings

private abbrev frame (w : Wrapper) (e : Edge) := w.writeFootprint ((operation w).2.image.output e.after)
  (stackPtr e.after).toNat (stackPtr e.after).toNat

private theorem initialWord {initial : RamState} {offset budget : Nat} (stk : Stack.Valid initial budget)
    (fit : offset ≤ budget) : MemReadable initial (stackPtr initial - BitVec.ofNat 64 offset) 8 := by
  have base := Common.CallFrame.stack_sub_toNat stk fit
  have range := Common.CallFrame.stack_bounds stk
  apply Common.Machine.memoryRegion_memReadable stk.1 stk.2.1
  · rw [base]
    change (stackPtr initial).toNat-budget ≤ (stackPtr initial).toNat-offset
    omega
  · rw [Common.Machine.stack_region_end,base]
    omega

section
variable {h e ret state initial f g n m} {w : Wrapper} {args : (operation w).1}
variable (key : (operation w).2.image ≠ .aesGcm) (v : EntryView e.after initial)
  (dep : Reached installed h e.before) (ep : Endpoint installed h e.before state)
  (call : CryptoCall (operation w).2.image e ret) (machine : MachineReady initial)
  (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
  (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)

include key v dep ep call valid fp src in
theorem keyStackWord {tick depth r p k} (here : KeyReach (keyBodyTable w key) (frame w e) (returnBoundary initial)
    v.watch initial (runnerRAM v) e.after tick r p k) (pos : stackPtr r = stackPtr initial - BitVec.ofNat 64 depth)
    (fit : depth ≤ w.stackBudget) :
    MemReadable r (stackPtr r) 8 ∧ ∀ j < 8, v.watch (stackPtr r + BitVec.ofNat 64 j) := by
  have stk := stackOfValid w valid
  have word := initialWord stk fit
  rw [pos]
  refine ⟨⟨word.low,fun j h => (here.backed _).1 (word.mem j h)⟩,?_⟩
  intro j hj
  have low := word.low
  apply ScalarStore.watchFootprint fp src (keyResidentAtCall w v dep ep call fp)
  · rw [BitVec.toNat_add,BitVec.toNat_ofNat]; omega
  · exact stackBytesInside w v call stk fit (by omega : 8 ≤ depth+8) ⟨j,hj,rfl⟩

include key v dep ep call machine valid fp src in
theorem popLocated {tick depth pc len dst}
    (base : StackPush.Located (keyBodyTable w key) (frame w e) (returnBoundary initial) v.watch initial (runnerRAM v)
      e.after tick GuardOp.live pc (depth+8)) (reg : StackPop.Registered (keyBodyTable w key) pc len dst)
    (fit : depth+8 ≤ w.stackBudget) :
    StackPush.Located (keyBodyTable w key) (frame w e) (returnBoundary initial) v.watch initial (runnerRAM v)
      e.after (tick+1) GuardOp.live (pc + BitVec.ofNat 64 len) depth := by
  have physical {r p k} (here : KeyReach (keyBodyTable w key) (frame w e) (returnBoundary initial) v.watch
      initial (runnerRAM v) e.after tick r p k) (i : StepInputs) :
      ∃ t q u, KeyOwned (keyBodyTable w key) (returnBoundary initial) v.watch (frame w e) r p k i t q u ∧
        KeyReady GuardOp.live t q u ∧ t.RIP = pc + BitVec.ofNat 64 len ∧
        stackPtr t = stackPtr initial - BitVec.ofNat 64 depth := by
    obtain ⟨pos,sp⟩ := base.position here
    obtain ⟨_,_,_,_,cur⟩ := here.cursor src
    obtain ⟨read,watch⟩ := keyStackWord key v dep ep call valid fp src here sp fit
    obtain ⟨t,q,u,owned,ready,held,_⟩ := StackPop.reached key v dep ep call machine valid fp src here reg
      (cur.fullCPU.rip.symm.trans pos) (base.paired.2 here) read watch i
    obtain ⟨_,top,ip⟩ := StackPop.progress held
    refine ⟨t,q,u,owned,ready,ip,?_⟩
    rw [top,sp,BitVec.ofNat_add,← BitVec.sub_sub]
    exact BitVec.sub_add_cancel _ (8 : BitVec 64)
  constructor
  · apply PairedPrefix.extend src base.paired (by omega)
    intro j r p k here lo hi _ i
    obtain rfl : j = tick := by omega
    obtain ⟨t,q,u,step,rd,_⟩ := physical here i
    exact ⟨t,q,u,step,rd⟩
  · intro r p k here
    apply here.afterOne src (fun t _ _ => t.RIP = pc + BitVec.ofNat 64 len ∧ stackPtr t = stackPtr initial - BitVec.ofNat 64 depth)
      (fun _ old => old)
    intro r p k before i
    obtain ⟨t,q,u,owned,_,pos⟩ := physical before i
    exact ⟨t,q,u,owned,pos⟩

end

/-- All five POPs in the key normalization helper, including RBX's one-byte
encoding and the four REX encodings for R12 through R15. -/
theorem keyPopRows {w : Wrapper} (key : (operation w).2.image ≠ .aesGcm) (image : (operation w).2.image = .hkdf) :
    StackPop.Registered (keyBodyTable w key) 0x20016689 1 3 ∧
    StackPop.Registered (keyBodyTable w key) 0x2001668a 2 12 ∧
    StackPop.Registered (keyBodyTable w key) 0x2001668c 2 13 ∧
    StackPop.Registered (keyBodyTable w key) 0x2001668e 2 14 ∧
    StackPop.Registered (keyBodyTable w key) 0x20016690 2 15 := by
  cases w <;> try contradiction
  all_goals exact ⟨StackRow.register rfl rfl rfl,StackRow.register rfl rfl rfl,StackRow.register rfl rfl rfl,
    StackRow.register rfl rfl rfl,StackRow.register rfl rfl rfl⟩

theorem keyFiveRestores {w h e ret state initial f g n m tick depth} {args : (operation w).1}
    (key : (operation w).2.image ≠ .aesGcm) (image : (operation w).2.image = .hkdf)
    (v : EntryView e.after initial) (dep : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall (operation w).2.image e ret) (machine : MachineReady initial)
    (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (base : StackPush.Located (keyBodyTable w key) (frame w e) (returnBoundary initial) v.watch initial (runnerRAM v)
      e.after tick GuardOp.live 0x20016689 (depth+40)) (fit : depth+40 ≤ w.stackBudget) :
    StackPush.Located (keyBodyTable w key) (frame w e) (returnBoundary initial) v.watch initial (runnerRAM v)
      e.after (tick+5) GuardOp.live 0x20016692 depth := by
  obtain ⟨bx,r12,r13,r14,r15⟩ := keyPopRows key image
  have p1 := popLocated key v dep ep call machine valid fp src (depth := depth+32) base bx fit
  have p2 := popLocated key v dep ep call machine valid fp src (depth := depth+24) p1 r12 (by omega)
  have p3 := popLocated key v dep ep call machine valid fp src (depth := depth+16) p2 r13 (by omega)
  have p4 := popLocated key v dep ep call machine valid fp src (depth := depth+8) p3 r14 (by omega)
  exact popLocated key v dep ep call machine valid fp src p4 r15 (by omega)

end ProvableZdr.Gate.Proof.Crypto.HkdfRows
