import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.Providers.PointAdd.Entry
import ProvableZdr.Gate.CryptoBridge.Walk.NestedStack
import ProvableZdr.Gate.CryptoBridge.Walk.NestedOperand
import ProvableZdr.Gate.CryptoBridge.Walk.LocatedLoad

set_option autoImplicit false
namespace ProvableZdr.Gate.CryptoBridge.P256Body.PointAdd
open Proof Proof.Crypto Spec Spec.Gate Prelude X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open P256.Proofs.Program P256.Proofs.Program.ScalarFrame
attribute [local instance] bodyBindings

/-- Source pointers and RSP while copying two coordinates into the multiplication arguments. -/
structure CopyOrigins {w : Wrapper} (image : (operation w).2.image = .p256) {e : Edge} {initial}
    (v : EntryView e.after initial) (s : RamState) (tick : Nat) (left right : BitVec 5) : Prop where
  pointers : ∀ {r p k}, KeyReach (keyBodyTable w (p256Key image)) (p256Owned w e) (returnBoundary initial)
    v.watch initial (runnerRAM v) e.after tick r p k →
    stackPtr r = stackPtr s - 632 ∧ r.GPR[gprIndex left] = s.regValue .rdi ∧
      r.GPR[gprIndex right] = s.regValue .rsi

private def keepsPointers {text} (body : BodyTable text) (pc : BitVec 64) (left right : BitVec 5) :=
  ∃ row, body.lookup pc.toNat = some row ∧ ∀ k, Component.reg 4 ∉ (row.effect k).components ∧
    Component.reg left ∉ (row.effect k).components ∧ Component.reg right ∉ (row.effect k).components

macro "copy_keeps" : tactic => `(tactic|
  exact ⟨_,rfl,fun _ => ⟨of_decide_eq_true rfl,of_decide_eq_true rfl,of_decide_eq_true rfl⟩⟩)

private theorem CopyOrigins.next {w : Wrapper} {image : (operation w).2.image = .p256} {e : Edge} {initial s}
    {v : EntryView e.after initial} {f g n m tick pc target left right live after}
    (orig : CopyOrigins image v s tick left right)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (first : P256At image v tick pc live) (last : P256At image v (tick+1) target after)
    (keep : keepsPointers table pc left right) : CopyOrigins image v s (tick+1) left right := by
  obtain ⟨row,lookup,away⟩ := forWrapper (key := p256Key image) image (fun body => keepsPointers body pc left right) keep
  exact ⟨fun here => ⟨RegisterEffect.AtPC.keepRegister (reg := 4) src first last (fun h => (orig.pointers h).1)
    ⟨row,lookup,fun k => (away k).1⟩ here,
    RegisterEffect.AtPC.keepRegister (reg := left) src first last (fun h => (orig.pointers h).2.1)
    ⟨row,lookup,fun k => (away k).2.1⟩ here,
    RegisterEffect.AtPC.keepRegister (reg := right) src first last (fun h => (orig.pointers h).2.2)
    ⟨row,lookup,fun k => (away k).2.2⟩ here⟩⟩

inductive CopyWord (left right : BitVec 5) : BitVec 64 → BitVec 64 → Prop where
  | left (x : ScalarLoad) (row : x.Registered table) (wide : x.bits = 64)
      (off : Nat) (fit : off+8 ≤ 96) (addr : ∀ r : RamState, x.addr r = BitVec.setWidth 64 r.GPR[gprIndex left] + BitVec.ofNat 64 off) :
      CopyWord left right x.pc (x.pc + BitVec.ofNat 64 x.length)
  | right (x : ScalarLoad) (row : x.Registered table) (wide : x.bits = 64)
      (off : Nat) (fit : off+8 ≤ 96) (addr : ∀ r : RamState, x.addr r = BitVec.setWidth 64 r.GPR[gprIndex right] + BitVec.ofNat 64 off) :
      CopyWord left right x.pc (x.pc + BitVec.ofNat 64 x.length)
  | save (x : ScalarStore) (row : x.Registered table) {value} (move : x.op = .move value)
      (wide : x.bits = 64) (off : Nat) (fit : off+8 ≤ 632)
      (addr : ∀ r : RamState, x.addr r = stackPtr r + BitVec.ofNat 64 off) :
      CopyWord left right x.pc (x.pc + BitVec.ofNat 64 x.length)

inductive CoordinateCopy (left right : BitVec 5) : Nat → BitVec 64 → BitVec 64 → Prop where
  | done {pc} : CoordinateCopy left right 0 pc pc
  | cons {pc mid stop n} (step : CopyWord left right pc mid) (keep : keepsPointers table pc left right)
      (rest : CoordinateCopy left right n mid stop) : CoordinateCopy left right (n+1) pc stop

section
variable {w : Wrapper} (image : (operation w).2.image = .p256) {args : (operation w).1}
    {h e ret state initial f g n m enter s}
    (v : EntryView e.after initial) (rc : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall (operation w).2.image e ret) (machine : MachineReady initial)
    (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (path : Advances (returnBoundary initial) enter initial s)
    (pre : CalleePre s (returnBoundary initial) 0x1051f0 96 96 920)
    (stack : ∀ a, (Stack.region s 920).Contains a → p256Owned w e a)
    (left : v.Covers (registerRegion s .rdi 96)) (right : v.Covers (registerRegion s .rsi 96))

include rc ep call machine valid fp src path pre stack left right in
private theorem copyWord {tick pc target l r live} (word : CopyWord l r pc target) (past : enter ≤ tick)
    (base : P256At image v tick pc live) (orig : CopyOrigins image v s tick l r) :
    P256At image v (tick+1) target live := by
  let key := p256Key image
  cases word with
  | left x row wide off fit addr =>
    apply RegisterEffect.AtPC.loadReachedOperand key v rc ep call machine valid fp src x
      (forWrapper image (fun b => x.Registered b) row) base
    intro a p k here
    rw [addr,(orig.pointers here).2.1,wide]
    exact here.regionOperand path past pre.outputBounded pre.outputAllocated left fit
  | right x row wide off fit addr =>
    apply RegisterEffect.AtPC.loadReachedOperand key v rc ep call machine valid fp src x
      (forWrapper image (fun b => x.Registered b) row) base
    intro a p k here
    rw [addr,(orig.pointers here).2.2,wide]
    exact here.regionOperand path past pre.inputBounded pre.inputAllocated right fit
  | save x row move wide off fit addr =>
    apply RegisterEffect.AtPC.storeCalleeSlot key v rc ep call machine valid fp src path past pre.stack stack x
      (forWrapper image (fun b => x.Registered b) row) move base _ (pre.avoids _ (by simp))
      (offset := 632-off) (by omega) (by rw [wide]; omega) (by rw [wide]; decide)
    intro a p k here
    exact (addr a).trans (scalar_stack_address (frameOffset := 632) (orig.pointers here).1 (by decide) (by omega))

include rc ep call machine valid fp src path pre stack left right in
theorem coordinateCopy {tick pc stop len l r live} (block : CoordinateCopy l r len pc stop) (past : enter ≤ tick)
    (base : P256At image v tick pc live) (orig : CopyOrigins image v s tick l r) :
    P256At image v (tick+len) stop live ∧ CopyOrigins image v s (tick+len) l r := by
  induction block generalizing tick with
  | done => exact ⟨base,orig⟩
  | cons word keep _ tail =>
    have mid := copyWord image v rc ep call machine valid fp src path pre stack left right word past base orig
    simpa only [Nat.add_succ,Nat.succ_add] using tail (Nat.le_succ_of_le past) mid (orig.next src base mid keep)

end

theorem xCoordinateCopy : CoordinateCopy 7 6 16 0x105207 0x10524d := by
  apply CoordinateCopy.cons (mid := 0x10520b) (CopyWord.left ⟨0x105207,4,.base 7 (.d8 24),64,0⟩
    (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) rfl 24 (by decide) (fun _ => rfl)) (by copy_keeps)
  apply CoordinateCopy.cons (mid := 0x105210) (CopyWord.save ⟨0x10520b,5,.sib 4 none 0 (.d8 64),64,.move (.reg 0)⟩
    (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ (by decide) rfl) rfl rfl 64 (by decide) (fun _ => rfl)) (by copy_keeps)
  apply CoordinateCopy.cons (mid := 0x105214) (CopyWord.left ⟨0x105210,4,.base 7 (.d8 16),64,0⟩
    (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) rfl 16 (by decide) (fun _ => rfl)) (by copy_keeps)
  apply CoordinateCopy.cons (mid := 0x105219) (CopyWord.save ⟨0x105214,5,.sib 4 none 0 (.d8 56),64,.move (.reg 0)⟩
    (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ (by decide) rfl) rfl rfl 56 (by decide) (fun _ => rfl)) (by copy_keeps)
  apply CoordinateCopy.cons (mid := 0x10521c) (CopyWord.left ⟨0x105219,3,.base 7 .none,64,0⟩
    (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) rfl 0 (by decide) (fun _ => rfl)) (by copy_keeps)
  apply CoordinateCopy.cons (mid := 0x105220) (CopyWord.left ⟨0x10521c,4,.base 7 (.d8 8),64,1⟩
    (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) rfl 8 (by decide) (fun _ => rfl)) (by copy_keeps)
  apply CoordinateCopy.cons (mid := 0x105225) (CopyWord.save ⟨0x105220,5,.sib 4 none 0 (.d8 48),64,.move (.reg 1)⟩
    (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ (by decide) rfl) rfl rfl 48 (by decide) (fun _ => rfl)) (by copy_keeps)
  apply CoordinateCopy.cons (mid := 0x10522a) (CopyWord.save ⟨0x105225,5,.sib 4 none 0 (.d8 40),64,.move (.reg 0)⟩
    (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ (by decide) rfl) rfl rfl 40 (by decide) (fun _ => rfl)) (by copy_keeps)
  apply CoordinateCopy.cons (mid := 0x10522e) (CopyWord.right ⟨0x10522a,4,.base 6 (.d8 24),64,0⟩
    (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) rfl 24 (by decide) (fun _ => rfl)) (by copy_keeps)
  apply CoordinateCopy.cons (mid := 0x105233) (CopyWord.save ⟨0x10522e,5,.sib 4 none 0 (.d8 32),64,.move (.reg 0)⟩
    (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ (by decide) rfl) rfl rfl 32 (by decide) (fun _ => rfl)) (by copy_keeps)
  apply CoordinateCopy.cons (mid := 0x105237) (CopyWord.right ⟨0x105233,4,.base 6 (.d8 16),64,0⟩
    (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) rfl 16 (by decide) (fun _ => rfl)) (by copy_keeps)
  apply CoordinateCopy.cons (mid := 0x10523c) (CopyWord.save ⟨0x105237,5,.sib 4 none 0 (.d8 24),64,.move (.reg 0)⟩
    (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ (by decide) rfl) rfl rfl 24 (by decide) (fun _ => rfl)) (by copy_keeps)
  apply CoordinateCopy.cons (mid := 0x10523f) (CopyWord.right ⟨0x10523c,3,.base 6 .none,64,0⟩
    (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) rfl 0 (by decide) (fun _ => rfl)) (by copy_keeps)
  apply CoordinateCopy.cons (mid := 0x105243) (CopyWord.right ⟨0x10523f,4,.base 6 (.d8 8),64,1⟩
    (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) rfl 8 (by decide) (fun _ => rfl)) (by copy_keeps)
  apply CoordinateCopy.cons (mid := 0x105248) (CopyWord.save ⟨0x105243,5,.sib 4 none 0 (.d8 16),64,.move (.reg 1)⟩
    (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ (by decide) rfl) rfl rfl 16 (by decide) (fun _ => rfl)) (by copy_keeps)
  apply CoordinateCopy.cons (mid := 0x10524d) (CopyWord.save ⟨0x105248,5,.sib 4 none 0 (.d8 8),64,.move (.reg 0)⟩
    (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ (by decide) rfl) rfl rfl 8 (by decide) (fun _ => rfl)) (by copy_keeps)
  exact .done

end ProvableZdr.Gate.CryptoBridge.P256Body.PointAdd
