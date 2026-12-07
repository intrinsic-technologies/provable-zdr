import ProvableZdr.Gate.CryptoBridge.Walk.EqualEnds
import ProvableZdr.Gate.CryptoBridge.Walk.NestedRestores
import ProvableZdr.Gate.CryptoBridge.Walk.NestedSaves
import ProvableZdr.Gate.CryptoBridge.Walk.RegisterSequence
import ProvableZdr.Gate.CryptoBridge.Walk.P256Sec1.AffineCompare
import P256.Proofs.Sec1.Affine.Uncompressed.Curve.Equality.Correct

namespace ProvableZdr.Gate.CryptoBridge.P256Body.Sec1
open Proof Proof.Crypto Spec Spec.Gate Prelude X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open P256.Proofs.Program P256.Proofs.Field P256.Proofs.SecretKeyFromBytes.Scalar
attribute [local instance] bodyBindings

/-- The scalar and Montgomery equality wrappers share the four-limb comparison body. -/
inductive ComparisonSite where | scalar | field

def ComparisonSite.offset : ComparisonSite → Nat | .scalar => 0x132c0 | .field => 0x143f0

def ComparisonSite.addr (site : ComparisonSite) (skip : Nat) : BitVec 64 :=
  P256.Spec.Program.Extracted.textAddress + BitVec.ofNat 64 (site.offset + skip)

private def ComparisonSite.displacement : ComparisonSite → BitVec 32 | .scalar => 0x5f9d | .field => 0x4e6d

private theorem arguments (site : ComparisonSite) (live) : RegisterEffect.Sequence table 3 (site.addr 1) live (site.addr 14) live := by
  apply RegisterEffect.Sequence.cons (target := (site.addr 4)) (after := live) (action := .keep)
    (by cases site <;> check_register_row) (fun _ h => h)
  apply RegisterEffect.Sequence.cons (target := (site.addr 9)) (after := live) (action := .keep)
    (by cases site <;> check_register_row) (fun _ h => h)
  exact .cons (action := .keep) (by cases site <;> check_register_row) (fun _ h => h) .stop

/-- Both wrappers compare four words at each operand and returns to its mask instruction. -/
theorem comparisonPrefix (site : ComparisonSite) {w : Wrapper} (image : (operation w).2.image = .p256) {args : (operation w).1}
    {h e ret state initial f g n m tick s live x y}
    (v : EntryView e.after initial) (rc : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall (operation w).2.image e ret) (machine : MachineReady initial)
    (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (entered : Advances (returnBoundary initial) tick initial s) (base : P256At image v tick (site.addr 0) live)
    (pre : CalleePre s (returnBoundary initial) (site.addr 0) 32 32 32)
    (left : Nat256At s (s.regValue .rdi) x) (right : Nat256At s (s.regValue .rsi) y)
    (leftRead : v.Covers (registerRegion s .rdi 32)) (rightRead : v.Covers (registerRegion s .rsi 32))
    (inside : ∀ a, (Stack.region s 32).Contains a → p256Owned w e a) :
    P256At image v (tick+51) (site.addr 19) := by
  let key := p256Key image
  obtain ⟨_,⟨b,c,four,spB,one,preC,di,dx,spC,topC⟩,_,_⟩ :=
    P256.Proofs.Generate.Zero.prefix_correct_exact (offset := site.offset) (disp := site.displacement)
      pre (by cases site <;> constructor <;> decide +kernel) left right
  have pages := pre.avoids (Stack.region s 32) (by simp)
  have p1 := StackPush.pushWithin key v rc ep call machine valid fp src entered pre.stack
    (fun a hit hp => pages a hit (.inr hp)) inside base (depth := 0)
    (fun here => by cases Option.some.inj (here.rawAdvances.1.symm.trans entered); exact (BitVec.sub_zero _).symm)
    (forWrapper image (fun tbl => StackPush.Registered tbl (site.addr 0) (site.addr 1) (.reg 0))
      (by cases site <;> exact StackPush.register rfl rfl rfl)) (Nat.le_refl _) (by decide) (by decide)
  have p4 := RegisterEffect.Sequence.run key v rc ep call machine valid fp src
    (forWrapper image (fun tbl => RegisterEffect.Sequence tbl 3 (site.addr 1) live (site.addr 14) live) (arguments site live)) p1.1
  have p5 := StackPush.pushWithin key v rc ep call machine valid fp src entered pre.stack
    (fun a hit hp => pages a hit (.inr hp)) inside p4 (depth := 8)
    (fun here => by cases Option.some.inj (here.rawAdvances.1.symm.trans (entered.trans four)); exact spB)
    (forWrapper image (fun tbl => StackPush.Registered tbl (site.addr 14) 0x119270 (.imm (site.addr 19)))
      (by cases site <;> exact StackPush.register rfl rfl rfl)) (by omega) (by decide) (by decide)
  have atC := (entered.trans four).trans one
  obtain ⟨a,start,st,head⟩ := equalStartRows image v rc ep call machine valid fp src p5.1 atC preC
  have atA := atC.trans start
  obtain ⟨a0,r0,s0,d0⟩ := equalMemoryLimbRows image v rc ep call machine valid fp src head atA preC st
    entered (by omega) pre leftRead rightRead di dx (by decide)
  obtain ⟨a1,r1,s1,d1⟩ := equalMemoryLimbRows image v rc ep call machine valid fp src d0 (atA.trans r0) preC s0
    entered (by omega) pre leftRead rightRead di dx (by decide)
  obtain ⟨a2,r2,s2,d2⟩ := equalMemoryLimbRows image v rc ep call machine valid fp src d1 ((atA.trans r0).trans r1) preC s1
    entered (by omega) pre leftRead rightRead di dx (by decide)
  obtain ⟨z,r3,s3,d3⟩ := equalMemoryLimbRows image v rc ep call machine valid fp src d2 (((atA.trans r0).trans r1).trans r2) preC s2
    entered (by omega) pre leftRead rightRead di dx (by decide)
  have atZ := (((atA.trans r0).trans r1).trans r2).trans r3
  have beforeRet := equalFinishAtRet image v rc ep call machine valid fp src d3 atZ preC s3
  obtain ⟨_,⟨u,five,_,retSP,retTop⟩,_,_,_⟩ := Equal.finish_exact preC s3.toStage
    (by simpa using s3.rip) s3.accumulator
  exact RegisterEffect.AtPC.returnWithin key v rc ep call machine valid fp src entered (by omega)
    pre.stack inside beforeRet (depth := 16)
    (forWrapper image (fun tbl => ∃ row, tbl.lookup 0x1192b9 = some row ∧ row.bytes = [0xc3]) ⟨_,rfl,rfl⟩)
    (fun here => by
      cases Option.some.inj (here.rawAdvances.1.symm.trans (atZ.trans five))
      exact ⟨retSP.trans spC,retTop.trans topC⟩) (by decide) (by cases site <;> decide)

/-- Pair the Montgomery comparison up to the mask instruction. -/
theorem fieldEqualityPrefix {w : Wrapper} (image : (operation w).2.image = .p256) {args : (operation w).1}
    {h e ret state initial f g n m tick s live x y}
    (v : EntryView e.after initial) (rc : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall (operation w).2.image e ret) (machine : MachineReady initial)
    (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (entered : Advances (returnBoundary initial) tick initial s) (base : P256At image v tick 0x1143f0 live)
    (pre : CalleePre s (returnBoundary initial) 0x1143f0 32 32 32)
    (left : MontgomeryAt s (s.regValue .rdi) x) (right : MontgomeryAt s (s.regValue .rsi) y)
    (leftRead : v.Covers (registerRegion s .rdi 32)) (rightRead : v.Covers (registerRegion s .rsi 32))
    (inside : ∀ a, (Stack.region s 32).Contains a → p256Owned w e a) :
    P256At image v (tick+51) 0x114403 :=
  comparisonPrefix .field image v rc ep call machine valid fp src entered base pre left.2 right.2 leftRead rightRead inside

end ProvableZdr.Gate.CryptoBridge.P256Body.Sec1
