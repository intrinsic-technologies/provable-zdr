import ProvableZdr.Gate.CryptoBridge.Walk.PointCoordinateStore
import ProvableZdr.Gate.CryptoBridge.Walk.P256At
import ProvableZdr.Gate.CryptoBridge.Walk.NestedStack
import ProvableZdr.Gate.CryptoBridge.Walk.LocatedLoad
import ProvableZdr.Gate.CryptoBridge.Walk.NestedOperand
import P256.Proofs.Projective.Add.Entry

set_option autoImplicit false
namespace ProvableZdr.Gate.CryptoBridge.P256Body.PointAdd
open Proof Proof.Crypto Spec Spec.Gate Prelude X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open P256.Proofs.Program P256.Proofs.Program.ScalarFrame
attribute [local instance] bodyBindings

/-- R14 holds the second point through its last source load. It becomes
an ordinary field temporary after the cross-term copies. -/
abbrev needsRight (pc : BitVec 64) : Prop := pc.toNat ≤ 0x105680

structure WorkOrigins {w : Wrapper} (image : (operation w).2.image = .p256) {e : Edge} {initial}
    (v : EntryView e.after initial) (s : RamState) (tick : Nat) (pc : BitVec 64) : Prop where
  pointers : ∀ {r p k}, KeyReach (keyBodyTable w (p256Key image)) (p256Owned w e) (returnBoundary initial)
    v.watch initial (runnerRAM v) e.after tick r p k → stackPtr r = stackPtr s - 632 ∧
    r.regValue .rbx = s.regValue .rdi ∧ (needsRight pc → r.regValue .r14 = s.regValue .rsi)

def KeepsWorkPointers {text} (body : BodyTable text) (pc next : BitVec 64) :=
  ∃ row, body.lookup pc.toNat = some row ∧ ∀ k, Component.reg 4 ∉ (row.effect k).components ∧
    Component.reg 3 ∉ (row.effect k).components ∧ (needsRight next →
      needsRight pc ∧ Component.reg 14 ∉ (row.effect k).components)

theorem WorkOrigins.next {w : Wrapper} {image : (operation w).2.image = .p256} {e : Edge} {initial s}
    {v : EntryView e.after initial} {f g n m tick pc target live after}
    (orig : WorkOrigins image v s tick pc)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (first : P256At image v tick pc live) (last : P256At image v (tick+1) target after)
    (keep : KeepsWorkPointers table pc target) : WorkOrigins image v s (tick+1) target := by
  obtain ⟨row,found,away⟩ := forWrapper (key := p256Key image) image (fun b => KeepsWorkPointers b pc target) keep
  constructor
  intro r p k here
  refine ⟨RegisterEffect.AtPC.keepRegister (reg := 4) src first last (fun h => (orig.pointers h).1)
      ⟨row,found,fun k => (away k).1⟩ here,
    RegisterEffect.AtPC.keepRegister (reg := 3) src first last (fun h => (orig.pointers h).2.1)
      ⟨row,found,fun k => (away k).2.1⟩ here,?_⟩
  intro needed
  exact RegisterEffect.AtPC.keepRegister (reg := 14) src first last
    (fun h => (orig.pointers h).2.2 ((away k).2.2 needed).1)
    ⟨row,found,fun k => ((away k).2.2 needed).2⟩ here

theorem pointOutputStore {w : Wrapper} (image : (operation w).2.image = .p256) {args : (operation w).1}
    {h e ret state initial f g n m enter tick s live}
    (v : EntryView e.after initial) (rc : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall (operation w).2.image e ret) (machine : MachineReady initial)
    (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (path : Advances (returnBoundary initial) enter initial s) (past : enter ≤ tick)
    (pre : CalleePre s (returnBoundary initial) 0x1051f0 96 96 920)
    (inside : ∀ a, (registerRegion s .rdi 96).Contains a → p256Owned w e a)
    (x : ScalarStore) (row : x.Registered table) {srcReg} (move : x.op = .move (.reg srcReg))
    (wide : x.bits = 64) (offset : Nat) (fit : offset+8 ≤ 96)
    (addr : ∀ r : RamState, x.addr r = r.regValue .rbx + BitVec.ofNat 64 offset)
    (orig : WorkOrigins image v s tick x.pc)
    (base : P256At image v tick x.pc live) : P256At image v (tick+1) (x.pc+BitVec.ofNat 64 x.length) live :=
  pointCoordinateStore image v rc ep call machine valid fp src path past pre inside x row move wide offset fit addr
    (fun here => (orig.pointers here).2.1) base

end ProvableZdr.Gate.CryptoBridge.P256Body.PointAdd
