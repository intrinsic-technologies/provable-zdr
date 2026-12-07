import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.Providers.PointAdd.Segments.Origins

set_option autoImplicit false
namespace ProvableZdr.Gate.CryptoBridge.P256Body.PointAdd
open Proof Proof.Crypto Spec Spec.Gate Prelude X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open P256.Proofs.Program P256.Proofs.Program.ScalarFrame
attribute [local instance] bodyBindings

inductive WorkStep : BitVec 64 → BitVec 64 → Prop where
  | reg {pc next} (row : RegisterEffect.Registered table pc next .keep) : WorkStep pc next
  | left (x : ScalarLoad) (row : x.Registered table) (wide : x.bits = 64)
      (off : Nat) (fit : off+8 ≤ 96) (addr : ∀ r : RamState, x.addr r = r.regValue .rbx + BitVec.ofNat 64 off) :
      WorkStep x.pc (x.pc+BitVec.ofNat 64 x.length)
  | right (x : ScalarLoad) (row : x.Registered table) (wide : x.bits = 64) (needed : needsRight x.pc)
      (off : Nat) (fit : off+8 ≤ 96) (addr : ∀ r : RamState, x.addr r = r.regValue .r14 + BitVec.ofNat 64 off) :
      WorkStep x.pc (x.pc+BitVec.ofNat 64 x.length)
  | loadStack (x : ScalarLoad) (row : x.Registered table) (wide : x.bits = 64)
      (off : Nat) (fit : off+8 ≤ 632) (addr : ∀ r : RamState, x.addr r = stackPtr r + BitVec.ofNat 64 off) :
      WorkStep x.pc (x.pc+BitVec.ofNat 64 x.length)
  | saveStack (x : ScalarStore) (row : x.Registered table) {srcReg} (move : x.op = .move (.reg srcReg)) (wide : x.bits = 64)
      (off : Nat) (fit : off+8 ≤ 632) (addr : ∀ r : RamState, x.addr r = stackPtr r + BitVec.ofNat 64 off) :
      WorkStep x.pc (x.pc+BitVec.ofNat 64 x.length)
  | output (x : ScalarStore) (row : x.Registered table) {srcReg} (move : x.op = .move (.reg srcReg)) (wide : x.bits = 64)
      (off : Nat) (fit : off+8 ≤ 96) (addr : ∀ r : RamState, x.addr r = r.regValue .rbx + BitVec.ofNat 64 off) :
      WorkStep x.pc (x.pc+BitVec.ofNat 64 x.length)

inductive WorkSegment : Nat → BitVec 64 → BitVec 64 → Prop where
  | done {pc} : WorkSegment 0 pc pc
  | cons {pc mid stop n} (step : WorkStep pc mid) (keep : KeepsWorkPointers table pc mid)
      (rest : WorkSegment n mid stop) : WorkSegment (n+1) pc stop

section
variable {w : Wrapper} (image : (operation w).2.image = .p256) {args : (operation w).1}
    {h e ret state initial f g n m enter s}
    (v : EntryView e.after initial) (rc : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall (operation w).2.image e ret) (machine : MachineReady initial)
    (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (path : Advances (returnBoundary initial) enter initial s)
    (pre : CalleePre s (returnBoundary initial) 0x1051f0 96 96 920)
    (inside : ∀ a, (registerRegion s .rdi 96).Contains a ∨ (Stack.region s 920).Contains a → p256Owned w e a)
    (left : v.Covers (registerRegion s .rdi 96)) (right : v.Covers (registerRegion s .rsi 96))

include rc ep call machine valid fp src path pre inside left right in
private theorem workStep {tick pc target live} (step : WorkStep pc target) (past : enter ≤ tick)
    (base : P256At image v tick pc live) (orig : WorkOrigins image v s tick pc) :
    P256At image v (tick+1) target live := by
  let key := p256Key image
  have stack : ∀ a, (Stack.region s 920).Contains a → p256Owned w e a := fun a h => inside a (.inr h)
  cases step with
  | reg row =>
    exact base.step key v rc ep call machine valid fp src (forWrapper image (fun b => RegisterEffect.Registered b _ _ .keep) row)
      (fun _ hf => hf)
  | left x row wide off fit addr =>
    apply RegisterEffect.AtPC.loadReachedOperand key v rc ep call machine valid fp src x (forWrapper image (fun b => x.Registered b) row) base
    intro a p k here
    rw [addr,(orig.pointers here).2.1,wide]
    exact here.regionOperand path past pre.outputBounded pre.outputAllocated left fit
  | right x row wide needed off fit addr =>
    apply RegisterEffect.AtPC.loadReachedOperand key v rc ep call machine valid fp src x (forWrapper image (fun b => x.Registered b) row) base
    intro a p k here
    rw [addr,(orig.pointers here).2.2 needed,wide]
    exact here.regionOperand path past pre.inputBounded pre.inputAllocated right fit
  | loadStack x row wide off fit addr =>
    apply RegisterEffect.AtPC.loadCalleeSlot key v rc ep call machine valid fp src path past pre.stack stack x
      (forWrapper image (fun b => x.Registered b) row) base _ (offset := 632-off) (by omega) (by rw [wide]; omega)
    intro a p k here
    exact (addr a).trans (scalar_stack_address (frameOffset := 632) (orig.pointers here).1 (by decide) (by omega))
  | saveStack x row move wide off fit addr =>
    apply RegisterEffect.AtPC.storeCalleeSlot key v rc ep call machine valid fp src path past pre.stack stack x
      (forWrapper image (fun b => x.Registered b) row) move base _ (pre.avoids _ (by simp)) (offset := 632-off)
      (by omega) (by rw [wide]; omega) (by rw [wide]; decide)
    intro a p k here
    exact (addr a).trans (scalar_stack_address (frameOffset := 632) (orig.pointers here).1 (by decide) (by omega))
  | output x row move wide off fit addr =>
    exact pointOutputStore image v rc ep call machine valid fp src path past pre
      (fun a h => inside a (.inl h)) x row move wide off fit addr orig base

include rc ep call machine valid fp src path pre inside left right in
theorem workSegment {tick pc stop len live} (block : WorkSegment len pc stop) (past : enter ≤ tick)
    (base : P256At image v tick pc live) (orig : WorkOrigins image v s tick pc) :
    P256At image v (tick+len) stop live ∧ WorkOrigins image v s (tick+len) stop := by
  induction block generalizing tick with
  | done => exact ⟨base,orig⟩
  | cons step keep _ tail =>
    have mid := workStep image v rc ep call machine valid fp src path pre inside left right step past base orig
    simpa only [Nat.add_succ,Nat.succ_add] using tail (Nat.le_succ_of_le past) mid (orig.next src base mid keep)

end
end ProvableZdr.Gate.CryptoBridge.P256Body.PointAdd
