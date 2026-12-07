import ProvableZdr.Gate.CryptoBridge.Walk.ProjectiveLoop.Blocks
import ProvableZdr.Gate.CryptoBridge.Walk.NestedSaves
import ProvableZdr.Gate.CryptoBridge.Walk.NestedRanges
import ProvableZdr.Gate.CryptoBridge.Walk.PointCoordinateStore

set_option autoImplicit false
namespace ProvableZdr.Gate.CryptoBridge.P256Body.LoopWalk.DoubleWalk
open Proof Proof.Crypto Spec Spec.Gate Prelude X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open P256.Spec.Program P256.Proofs.Program P256.Proofs.Program.ScalarFrame
open Sec1
attribute [local instance] bodyBindings

/-- A straight-line block that reads or writes the in-place projective point through RBX. -/
inductive PointStep : BitVec 64 → BitVec 64 → Prop where
  | frame {pc next} (row : StackBlock table 728 1016 1 pc next) : PointStep pc next
  | read (x : ScalarLoad) (row : x.Registered table) (wide : x.bits=64)
      (off : Nat) (fits : off+8 ≤ 96) (addr : ∀ r : RamState, x.addr r = r.regValue .rbx+BitVec.ofNat 64 off) :
      PointStep x.pc (x.pc+BitVec.ofNat 64 x.length)
  | write (x : ScalarStore) (row : x.Registered table) {reg} (move : x.op = .move (.reg reg)) (wide : x.bits=64)
      (off : Nat) (fits : off+8 ≤ 96) (addr : ∀ r : RamState, x.addr r = r.regValue .rbx+BitVec.ofNat 64 off) :
      PointStep x.pc (x.pc+BitVec.ofNat 64 x.length)

def KeepsPoint {text} (tbl : BodyTable text) (pc : BitVec 64) : Prop :=
  ∃ row, tbl.lookup pc.toNat = some row ∧ ∀ k, Component.reg 4 ∉ (row.effect k).components ∧
    Component.reg 3 ∉ (row.effect k).components

inductive PointBlock : Nat → BitVec 64 → BitVec 64 → Prop where
  | stop {pc} : PointBlock 0 pc pc
  | cons {pc mid stop n} (step : PointStep pc mid) (keep : KeepsPoint table pc) (tail : PointBlock n mid stop) :
      PointBlock (n+1) pc stop

section
variable {w : Wrapper} (image : (operation w).2.image = .p256) {args : (operation w).1}
    {h e ret state initial f g n m first s} (v : EntryView e.after initial)
    (rc : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall (operation w).2.image e ret) (machine : MachineReady initial)
    (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (entered : Advances (returnBoundary initial) first initial s)
    (pre : CalleePre s (returnBoundary initial) 0x105d80 0 96 1016 .rdi)
    (inside : ∀ a, (Stack.region s 1016).Contains a → p256Owned w e a)
    (covered : v.Covers (registerRegion s .rdi 96))
    (dest : ∀ a, (registerRegion s .rdi 96).Contains a → p256Owned w e a)

private abbrev positions (image : (operation w).2.image = .p256) (v : EntryView e.after initial) {s : RamState} (tick : Nat) := ∀ {r p k}, KeyReach (keyBodyTable w (p256Key image)) (p256Owned w e)
  (returnBoundary initial) v.watch initial (runnerRAM v) e.after tick r p k →
  stackPtr r = stackPtr s-728 ∧ r.regValue .rbx = s.regValue .rdi

include rc ep call machine valid fp src entered pre inside covered dest in
theorem runPointBlock {tick pc stop n} (block : PointBlock n pc stop) (past : first ≤ tick)
    (base : P256At image v tick pc (fun _ => False)) (ptrs : positions image v (s := s) tick) :
    P256At image v (tick+n) stop (fun _ => False) := by
  let key := p256Key image
  induction block generalizing tick with
  | stop => exact base
  | @cons pc mid stop n step keep tail ih =>
    have next : P256At image v (tick+1) mid (fun _ => False) := by
      cases step with
      | frame row =>
        exact (StackBlock.runWithin key v rc ep call machine valid fp src entered pre.stack inside
          (pre.avoids _ (by simp)) (by decide) (by decide)
          (forWrapper image (fun b => StackBlock b 728 1016 1 _ _) row) past ⟨base,fun h => (ptrs h).1⟩).atPC
      | read x row wide off fits addr =>
        apply RegisterEffect.AtPC.loadReachedOperand key v rc ep call machine valid fp src x (forWrapper image (fun b => x.Registered b) row) base
        intro r p k here
        rw [addr,(ptrs here).2,wide]
        exact here.regionOperand entered past pre.outputBounded pre.outputAllocated covered fits
      | write x row move wide off fits addr =>
        exact pointCoordinateStore image v rc ep call machine valid fp src entered past pre dest x row move wide off fits addr
          (fun here => (ptrs here).2) base
    obtain ⟨row,found,away⟩ := forWrapper (key := key) image (fun b => KeepsPoint b pc) keep
    have ptrs' : positions image v (s := s) (tick+1) := fun here =>
      ⟨RegisterEffect.AtPC.keepRegister (reg := 4) src base next (fun h => (ptrs h).1) ⟨row,found,fun k => (away k).1⟩ here,
       RegisterEffect.AtPC.keepRegister (reg := 3) src base next (fun h => (ptrs h).2) ⟨row,found,fun k => (away k).2⟩ here⟩
    simpa only [Nat.add_comm 1,Nat.add_assoc] using ih (by omega) next ptrs'

end
end ProvableZdr.Gate.CryptoBridge.P256Body.LoopWalk.DoubleWalk
