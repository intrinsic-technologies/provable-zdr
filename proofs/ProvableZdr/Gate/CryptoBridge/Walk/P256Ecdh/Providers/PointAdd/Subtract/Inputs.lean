import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.Providers.PointAdd.Subtract.Saves
import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.Providers.PointAdd.Subtract.Steps

set_option autoImplicit false
namespace ProvableZdr.Gate.CryptoBridge.P256Body.PointAdd
open Proof Proof.Crypto Spec Spec.Gate Prelude X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open P256.Proofs.Program P256.Proofs.Field
attribute [local instance] bodyBindings

private def keepsSources {text} (body : BodyTable text) (pc : BitVec 64) :=
  ∃ row, body.lookup pc.toNat = some row ∧ ∀ k, Component.reg 6 ∉ (row.effect k).components ∧
    Component.reg 2 ∉ (row.effect k).components

local macro "sub_preserves" : tactic => `(tactic|
  exact ⟨_,rfl,fun _ => ⟨of_decide_eq_true rfl,of_decide_eq_true rfl⟩⟩)

section
variable {w : Wrapper} (image : (operation w).2.image = .p256) {args : (operation w).1}
    {h e ret state initial f g n m enter s}
    (v : EntryView e.after initial) (rc : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall (operation w).2.image e ret) (machine : MachineReady initial)
    (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (path : Advances (returnBoundary initial) enter initial s) (pre : BinaryFieldPre s (returnBoundary initial) 0x113f20 24)
    (inside : ∀ a, (Stack.region s 24).Contains a → p256Owned w e a)

include rc ep call machine valid fp src path pre inside in
theorem fieldSubtractInputs (left : v.Covers (registerRegion s .rsi 32))
    (right : v.Covers (registerRegion s .rdx 32)) (start : P256At image v enter 0x113f20 (fun _ => False)) :
    P256At image v (enter+13) 0x113f48 fieldCarry ∧ SubAddresses image v s (enter+13) := by
  let key := p256Key image
  obtain ⟨u,raw,p0⟩ := fieldSubtractSaves image v rc ep call machine valid fp src path pre start inside
  have toU := path.trans raw.execution
  let origins (j : Nat) := ∀ {r p k}, KeyReach (keyBodyTable w key) (p256Owned w e) (returnBoundary initial) v.watch
    initial (runnerRAM v) e.after (enter+j) r p k → r.regValue .rsi = s.regValue .rsi ∧ r.regValue .rdx = s.regValue .rdx
  have o0 : origins 3 := by
    intro r p k here
    cases Option.some.inj (here.rawAdvances.1.symm.trans toU)
    exact ⟨raw.agrees.read (n := 64) (r := 6) (by simp [Subtract.prologueComponents]),
      raw.agrees.read (n := 64) (r := 2) (by simp [Subtract.prologueComponents])⟩
  have a0 : SubAddresses image v s (enter+3) := by
    refine ⟨?_⟩
    intro r p k here
    cases Option.some.inj (here.rawAdvances.1.symm.trans toU)
    exact ⟨raw.rsp,raw.agrees.read (n := 64) (r := 7) (by simp [Subtract.prologueComponents])⟩
  have keep {j pc next a b} (first : P256At image v (enter+j) pc a) (last : P256At image v (enter+(j+1)) next b)
      (old : origins j) (kept : keepsSources table pc) : origins (j+1) := by
    obtain ⟨row,lookup,away⟩ := forWrapper (key := key) image (fun body => keepsSources body pc) kept
    intro r p k here
    exact ⟨RegisterEffect.AtPC.keepRegister (reg := 6) src first last (fun h => (old h).1)
        ⟨row,lookup,fun k => (away k).1⟩ here,
      RegisterEffect.AtPC.keepRegister (reg := 2) src first last (fun h => (old h).2)
        ⟨row,lookup,fun k => (away k).2⟩ here⟩
  have leftLoad {j live off} (x : ScalarLoad) (row : x.Registered table) (bits : x.bits = 64)
      (addr : ∀ a : RamState, x.addr a = a.regValue .rsi + BitVec.ofNat 64 off) (fits : off+8 ≤ 32)
      (first : P256At image v (enter+j) x.pc live) (old : origins j) :
      P256At image v (enter+(j+1)) (x.pc+BitVec.ofNat 64 x.length) live := by
    apply RegisterEffect.AtPC.loadReachedOperand key v rc ep call machine valid fp src x
      (forWrapper image (fun body => x.Registered body) row) first
    intro r p k here
    rw [addr,(old here).1,bits]
    exact here.regionOperand path (by omega) pre.inputBounded pre.inputAllocated left fits
  have rightLoad {j live off} (x : ScalarLoad) (row : x.Registered table) (bits : x.bits = 64)
      (addr : ∀ a : RamState, x.addr a = a.regValue .rdx + BitVec.ofNat 64 off) (fits : off+8 ≤ 32)
      (first : P256At image v (enter+j) x.pc live) (old : origins j) :
      P256At image v (enter+(j+1)) (x.pc+BitVec.ofNat 64 x.length) live := by
    apply RegisterEffect.AtPC.loadReachedOperand key v rc ep call machine valid fp src x
      (forWrapper image (fun body => x.Registered body) row) first
    intro r p k here
    rw [addr,(old here).2,bits]
    exact here.regionOperand path (by omega) pre.rightBounded pre.rightAllocated right fits
  have p1 := leftLoad (j := 3) (off := 0) ⟨0x113f24,3,.base 6 .none,64,9⟩
    (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) rfl (fun _ => rfl) (by decide) p0 o0
  have a1 := a0.next src p0 p1 (by sub_preserves)
  have o1 : origins 4 := keep p0 p1 o0 (by sub_preserves)
  have p2 := leftLoad (j := 4) (off := 8) ⟨0x113f27,4,.base 6 (.d8 8),64,8⟩
    (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) rfl (fun _ => rfl) (by decide) p1 o1
  have a2 := a1.next src p1 p2 (by sub_preserves)
  have o2 : origins 5 := keep p1 p2 o1 (by sub_preserves)
  have p3 := leftLoad (j := 5) (off := 16) ⟨0x113f2b,4,.base 6 (.d8 16),64,10⟩
    (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) rfl (fun _ => rfl) (by decide) p2 o2
  have a3 := a2.next src p2 p3 (by sub_preserves)
  have o3 : origins 6 := keep p2 p3 o2 (by sub_preserves)
  have p4 := leftLoad (j := 6) (off := 24) ⟨0x113f2f,4,.base 6 (.d8 24),64,1⟩
    (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) rfl (fun _ => rfl) (by decide) p3 o3
  have a4 := a3.next src p3 p4 (by sub_preserves)
  have o4 : origins 7 := keep p3 p4 o3 (by sub_preserves)
  have p5 := rightLoad (j := 7) (off := 0) ⟨0x113f33,3,.base 2 .none,64,14⟩
    (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) rfl (fun _ => rfl) (by decide) p4 o4
  have a5 := a4.next src p4 p5 (by sub_preserves)
  have o5 : origins 8 := keep p4 p5 o4 (by sub_preserves)
  have p6 := rightLoad (j := 8) (off := 8) ⟨0x113f36,4,.base 2 (.d8 8),64,3⟩
    (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) rfl (fun _ => rfl) (by decide) p5 o5
  have a6 := a5.next src p5 p6 (by sub_preserves)
  have o6 : origins 9 := keep p5 p6 o5 (by sub_preserves)
  have p7 := rightLoad (j := 9) (off := 16) ⟨0x113f3a,4,.base 2 (.d8 16),64,11⟩
    (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) rfl (fun _ => rfl) (by decide) p6 o6
  have a7 := a6.next src p6 p7 (by sub_preserves)
  have o7 : origins 10 := keep p6 p7 o6 (by sub_preserves)
  have p8 := rightLoad (j := 10) (off := 24) ⟨0x113f3e,4,.base 2 (.d8 24),64,6⟩
    (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) rfl (fun _ => rfl) (by decide) p7 o7
  have a8 := a7.next src p7 p8 (by sub_preserves)
  have mov : P256At image v (enter+12) 0x113f45 (fun _ => False) :=
    p8.step key v rc ep call machine valid fp src
      (forWrapper image (fun b => RegisterEffect.Registered b 0x113f42 0x113f45 .keep)
        (by check_register_row)) (fun _ hf => hf)
  have sub : P256At image v (enter+13) 0x113f48 fieldCarry := by
    apply mov.step key v rc ep call machine valid fp src
      (forWrapper image (fun b => RegisterEffect.Registered b 0x113f45 0x113f48 (.write fieldCarry)) ?_)
      (fun _ h => h)
    apply RegisterEffect.register rfl rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) _ (fun _ => rfl) rfl
    intro r
    exact ⟨_,rfl,by intro f h; change f = .CF at h; subst f; rfl⟩
  exact ⟨sub,(a8.next src p8 mov (by sub_preserves)).next src mov sub (by sub_preserves)⟩

end
end ProvableZdr.Gate.CryptoBridge.P256Body.PointAdd
