import ProvableZdr.Gate.CryptoBridge.Walk.P256Sec1.NestedStore
import ProvableZdr.Gate.CryptoBridge.Walk.P256TableFacts
import ProvableZdr.Gate.CryptoBridge.Walk.NestedRestores
import ProvableZdr.Gate.CryptoBridge.Walk.RegisterGuard
import ProvableZdr.Gate.CryptoBridge.Walk.LocatedLoad
import ProvableZdr.Gate.CryptoBridge.Walk.P256At
import ProvableZdr.Gate.CryptoBridge.Walk.P256Sec1.StackBlock
import P256.Proofs.SecretKeyFromBytes.Choice

namespace ProvableZdr.Gate.CryptoBridge.P256Body
open Proof Proof.Crypto Spec Spec.Gate Prelude X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open P256.Proofs.Program Sec1
attribute [local instance] bodyBindings

private abbrev choiceStore : ScalarStore := ⟨0x119074,4,.sib 4 none 0 .none,8,.move (.reg 7)⟩
private abbrev choiceLoad : ScalarLoad := ⟨0x119078,4,.sib 4 none 0 .none,8,0⟩

/-- The five choice instructions can also be entered by a tail jump. -/
theorem choiceBodyRows {w : Wrapper} (image : (operation w).2.image = .p256) {args : (operation w).1}
    {h e ret state initial f g n m first j s t live entryPC input output reserve depth target}
    (v : EntryView e.after initial) (rc : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall (operation w).2.image e ret) (machine : MachineReady initial)
    (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (entered : Advances (returnBoundary initial) first initial s) (past : first ≤ j)
    (toT : Advances (returnBoundary initial) j initial t) (pre : CalleePre s (returnBoundary initial) entryPC input output reserve)
    (inside : ∀ a, (Stack.region s reserve).Contains a → p256Owned w e a)
    (position : stackPtr t = stackPtr s - BitVec.ofNat 64 depth)
    (word : stackTop t = target) (fits : depth+1 ≤ reserve) (low : target.toNat < 2^32)
    (marks : P256.Proofs.SecretKeyFromBytes.ChoicePositions (returnBoundary initial) t)
    (base : P256At image v j 0x119070 live) :
    P256At image v (j+5) target (fun _ => False) := by
  let key := p256Key image
  have p2 : BodyAt w key v (j+1) 0x119074 GuardOp.live :=
    base.step key v rc ep call machine valid fp src (action := .write (fun _ => True))
      (forWrapper image (fun tbl => RegisterEffect.Registered tbl 0x119070 0x119074 _) (by check_register_row))
      (fun _ _ => trivial)
  obtain ⟨slot,toSlot,_,slotSP⟩ := marks.byteSlot
  have pos {r p k} (here : KeyReach (keyBodyTable w key) (outerFrame w e) (returnBoundary initial)
      v.watch initial (runnerRAM v) e.after (j+1) r p k) : stackPtr r = stackPtr s-BitVec.ofNat 64 (depth+1) := by
    cases Option.some.inj (here.rawAdvances.1.symm.trans (toT.trans toSlot))
    rw [slotSP,position,BitVec.sub_sub]
    simp only [BitVec.ofNat_add]
    rfl
  have p3 := RegisterEffect.AtPC.storeCalleeSlot key v rc ep call machine valid fp src entered
    (by omega) pre.stack inside choiceStore
    (forWrapper image (fun tbl => choiceStore.Registered tbl)
      (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ (by decide) rfl))
    rfl p2 (offset := depth+1) (fun here => (BitVec.add_zero _).trans (pos here))
    (pre.avoids _ (by simp)) (by omega) (by change 1 ≤ depth+1+8; omega) (by decide)
  have same3 {r p k} (here : KeyReach (keyBodyTable w key) (outerFrame w e) (returnBoundary initial)
      v.watch initial (runnerRAM v) e.after (j+2) r p k) := RegisterEffect.AtPC.keepRegister (reg := 4) src p2 p3 pos
    (forWrapper image (fun tbl => RegisterEffect.PreservesStack tbl 0x119074) ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩) here
  have p4 := RegisterEffect.AtPC.loadCalleeSlot key v rc ep call machine valid fp src entered (by omega)
    pre.stack inside choiceLoad
    (forWrapper image (fun tbl => choiceLoad.Registered tbl) (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl))
    p3 (offset := depth+1) (fun here => (BitVec.add_zero _).trans (same3 here)) (by omega) (by change 1 ≤ depth+1+8; omega)
  have p5 : BodyAt w key v (j+4) 0x119080 GuardOp.live :=
    p4.step key v rc ep call machine valid fp src (action := .write (fun _ => True))
      (forWrapper image (fun tbl => RegisterEffect.Registered tbl 0x11907c 0x119080 _) (by check_register_row))
      (fun _ _ => trivial)
  obtain ⟨z,toRet,_,spRet,topRet⟩ := marks.beforeRet
  have p6 := RegisterEffect.AtPC.returnWithin key v rc ep call machine valid fp src entered (by omega)
    pre.stack inside p5 (target := target) (depth := depth)
    (forWrapper image (fun tbl => ∃ row, tbl.lookup 0x119080 = some row ∧ row.bytes = [0xc3]) ⟨_,rfl,rfl⟩)
    (fun here => by
      cases Option.some.inj (here.rawAdvances.1.symm.trans (toT.trans toRet))
      exact ⟨spRet.trans position,topRet.trans word⟩) (by omega) low
  exact nestedEntry p6

theorem nestedChoice {w : Wrapper} (image : (operation w).2.image = .p256) {args : (operation w).1}
    {h e ret state initial f g n m first j s t live entryPC input output reserve depth pc}
    (v : EntryView e.after initial) (rc : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall (operation w).2.image e ret) (machine : MachineReady initial)
    (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (entered : Advances (returnBoundary initial) first initial s) (past : first ≤ j)
    (toT : Advances (returnBoundary initial) j initial t) (pre : CalleePre s (returnBoundary initial) entryPC input output reserve)
    (inside : ∀ a, (Stack.region s reserve).Contains a → p256Owned w e a)
    (position : stackPtr t = stackPtr s - BitVec.ofNat 64 depth)
    (fits : depth+9 ≤ reserve) (aligned : depth % 8 = 0) (low : (pc+5).toNat < 2^32)
    (site : StackPush.Registered table pc 0x119070 (.imm (pc+5)))
    (marked : ∃ c, Advances (returnBoundary initial) 1 t c ∧ stackPtr c = stackPtr s - BitVec.ofNat 64 (depth+8) ∧
      stackTop c = pc+5 ∧ P256.Proofs.SecretKeyFromBytes.ChoicePositions (returnBoundary initial) c)
    (base : P256At image v j pc live) :
    P256At image v (j+6) (pc+5) (fun _ => False) := by
  let key := p256Key image
  obtain ⟨c,one,sp,word,marks⟩ := marked
  have loc : StackAt (w := w) (key := key) v s j pc live depth :=
    ⟨base,fun here => by cases Option.some.inj (here.rawAdvances.1.symm.trans toT); exact position⟩
  have p1 := StackAt.push key v rc ep call machine valid fp src entered past loc
    (forWrapper image (fun tbl => StackPush.Registered tbl _ 0x119070 (.imm (pc+5))) site)
    pre.stack (fun a ha hp => pre.avoids _ (by simp) a ha (.inr hp)) inside (by omega) aligned
  exact choiceBodyRows image v rc ep call machine valid fp src entered (by omega) (toT.trans one)
    pre inside sp word (by omega) low marks p1.atPC

end ProvableZdr.Gate.CryptoBridge.P256Body
