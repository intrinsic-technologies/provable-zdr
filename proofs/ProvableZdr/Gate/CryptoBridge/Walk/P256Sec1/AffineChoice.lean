import P256.Proofs.Sec1.Affine.Uncompressed.Parse.ChoiceCall
import ProvableZdr.Gate.CryptoBridge.Walk.StackPreservation
import ProvableZdr.Gate.CryptoBridge.Walk.P256Sec1.NestedStore
import ProvableZdr.Gate.CryptoBridge.Walk.P256TableFacts
import ProvableZdr.Gate.CryptoBridge.Walk.NestedRestores
import ProvableZdr.Gate.CryptoBridge.Walk.RegisterGuard
import ProvableZdr.Gate.CryptoBridge.Walk.LocatedLoad
import P256.Proofs.Sec1.Affine.Uncompressed.Parse.ChoicePositions

namespace ProvableZdr.Gate.CryptoBridge.P256Body.Sec1
open Proof Proof.Crypto Spec Spec.Gate X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open Prelude P256.Spec.Program P256.Spec.Program.Routines P256.Proofs.Program
open P256.Proofs.Sec1 P256.Proofs.Sec1.Affine P256.Proofs.Sec1.Affine.Uncompressed.Parse
attribute [local instance] bodyBindings

private abbrev choiceStore : ScalarStore := ⟨0x119074,4,.sib 4 none 0 .none,8,.move (.reg 7)⟩
private abbrev choiceLoad : ScalarLoad := ⟨0x119078,4,.sib 4 none 0 .none,8,0⟩

/-- Run the shared validity helper at a measured direct CALL, including its
one-byte stack spill and RET to the branch-specific continuation. -/
theorem choiceWithin {h e ret state initial f g n m first j s t live}
    {w : Wrapper} {args : (operation w).1} (image : (operation w).2.image = .p256)
    (key : (operation w).2.image ≠ .aesGcm) (v : EntryView e.after initial) (rc : Reached installed h e.before)
    (ep : Endpoint installed h e.before state) (call : CryptoCall (operation w).2.image e ret)
    (machine : MachineReady initial) (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (entered : Advances (returnBoundary initial) first initial s) (past : first ≤ j)
    (toT : Advances (returnBoundary initial) j initial t)
    {entry : BitVec 64} {input output reserve depth : Nat} {reg : Syntax.Reg}
    (pre : CalleePre s (returnBoundary initial) entry input output reserve reg)
    (inside : ∀ a, (Stack.region s reserve).Contains a → outerFrame w e a)
    (frame : ScalarFrame.FrameState s t output reserve (BitVec.ofNat 64 depth))
    (saved : 48 ≤ depth) (fits : depth+9 ≤ reserve) (aligned : (depth+8)%8 = 0)
    (off : Nat) (disp : BitVec 32) (pc : BitVec 64) (within : off+5 < 118431)
    (code : Extracted.textBytes.toListFrom off 5 = encodeCallRel32 disp)
    (target : branchTarget (Extracted.textAddress+BitVec.ofNat 64 off) 5 (disp.signExtend 64) = 0x119070)
    (ip : t.RIP = Extracted.textAddress+BitVec.ofNat 64 off)
    (resume : Extracted.textAddress+BitVec.ofNat 64 off+5 = pc)
    (site : StackPush.Registered table (Extracted.textAddress+BitVec.ofNat 64 off) 0x119070 (.imm pc))
    (base : BodyAt w key v j (Extracted.textAddress+BitVec.ofNat 64 off) live) :
    BodyAt w key v (j+6) pc (fun _ => False) := by
  obtain ⟨c,one,sp,word,marks⟩ := Choice.positionsWithin pre frame saved fits aligned off disp within code target ip
  have loc : StackAt (w := w) (key := key) v s j (P256.Spec.Program.Extracted.textAddress+BitVec.ofNat 64 off) live depth :=
    ⟨base,fun here => by cases Option.some.inj (here.rawAdvances.1.symm.trans toT); exact frame.rsp⟩
  have p1 := StackAt.push key v rc ep call machine valid fp src entered past loc
    (forWrapper image (fun tbl => StackPush.Registered tbl _ 0x119070 (.imm pc)) site)
    pre.stack (fun a ha hp => pre.avoids _ (by simp) a ha (.inr hp)) inside (by omega) (by omega)
  have p2 : BodyAt w key v (j+2) 0x119074 GuardOp.live :=
    p1.atPC.step key v rc ep call machine valid fp src (action := .write (fun _ => True))
      (forWrapper image (fun tbl => RegisterEffect.Registered tbl 0x119070 0x119074 _) (by check_register_row))
      (fun _ _ => trivial)
  obtain ⟨slot,toSlot,_,slotSP⟩ := marks.byteSlot
  have pos {r p k} (here : KeyReach (keyBodyTable w key) (outerFrame w e) (returnBoundary initial)
      v.watch initial (runnerRAM v) e.after (j+2) r p k) : stackPtr r = stackPtr s-BitVec.ofNat 64 (depth+9) := by
    cases Option.some.inj (here.rawAdvances.1.symm.trans ((toT.trans one).trans toSlot))
    have offset : BitVec.ofNat 64 (depth+8)+1 = BitVec.ofNat 64 (depth+9) := by
      simp only [BitVec.ofNat_add,BitVec.add_assoc]; rfl
    rw [slotSP,sp,BitVec.sub_sub,offset]
  have p3 := RegisterEffect.AtPC.storeCalleeSlot key v rc ep call machine valid fp src entered
    (by omega) pre.stack inside choiceStore
    (forWrapper image (fun tbl => choiceStore.Registered tbl)
      (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ (by decide) rfl))
    rfl p2 (offset := depth+9) (fun here => (BitVec.add_zero _).trans (pos here))
    (pre.avoids _ (by simp)) fits (by change 1 ≤ depth+9+8; omega) (by decide)
  have same3 {r p k} (here : KeyReach (keyBodyTable w key) (outerFrame w e) (returnBoundary initial)
      v.watch initial (runnerRAM v) e.after (j+3) r p k) := RegisterEffect.AtPC.keepRegister (reg := 4) src p2 p3 pos
    (forWrapper image (fun tbl => RegisterEffect.PreservesStack tbl 0x119074) ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩) here
  have p4 := RegisterEffect.AtPC.loadCalleeSlot key v rc ep call machine valid fp src entered (by omega)
    pre.stack inside choiceLoad
    (forWrapper image (fun tbl => choiceLoad.Registered tbl) (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl))
    p3 (offset := depth+9) (fun here => (BitVec.add_zero _).trans (same3 here)) fits (by change 1 ≤ depth+9+8; omega)
  have p5 : BodyAt w key v (j+5) 0x119080 GuardOp.live :=
    p4.step key v rc ep call machine valid fp src (action := .write (fun _ => True))
      (forWrapper image (fun tbl => RegisterEffect.Registered tbl 0x11907c 0x119080 _) (by check_register_row))
      (fun _ _ => trivial)
  obtain ⟨z,toRet,_,spRet,topRet⟩ := marks.beforeRet
  have p6 := RegisterEffect.AtPC.returnWithin key v rc ep call machine valid fp src entered (by omega)
    pre.stack inside p5 (target := pc) (depth := depth+8)
    (forWrapper image (fun tbl => ∃ row, tbl.lookup 0x119080 = some row ∧ row.bytes = [0xc3]) ⟨_,rfl,rfl⟩)
    (fun here => by
      cases Option.some.inj (here.rawAdvances.1.symm.trans ((toT.trans one).trans toRet))
      exact ⟨spRet.trans sp,topRet.trans (word.trans resume)⟩) (by omega) (P256.Proofs.Program.inProgram_low (by
        rw [← resume]
        have low := P256.Proofs.Program.inProgram_of_textOffset (off+5) within
        rw [BitVec.ofNat_add] at low
        change InProgram (Extracted.textAddress+(BitVec.ofNat 64 off+5)) at low
        simpa only [BitVec.add_assoc] using low))
  exact nestedEntry p6

set_option maxRecDepth 16384 in
/-- Follow the six instructions of either validity-byte call, including the
unaligned scratch byte below the saved return address. -/
theorem affineChoiceCall {h e ret state initial f g n m first j s t bytes live}
    {w : Wrapper} {args : (operation w).1} (image : (operation w).2.image = .p256)
    (key : (operation w).2.image ≠ .aesGcm) (v : EntryView e.after initial) (rc : Reached installed h e.before)
    (ep : Endpoint installed h e.before state) (call : CryptoCall (operation w).2.image e ret)
    (machine : MachineReady initial) (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (entered : Advances (returnBoundary initial) first initial s) (past : first ≤ j)
    (toT : Advances (returnBoundary initial) j initial t) (pre : AffineDecodePre s (returnBoundary initial) bytes)
    (inside : ∀ a, (Stack.region s 3360).Contains a → outerFrame w e a)
    (frame : Frame s t) (y : Bool) (rip : t.RIP = if y then 0x110734 else 0x110905)
    (base : BodyAt w key v j (if y then 0x110734 else 0x110905) live) :
    let pc : BitVec 64 := if y then 0x110739 else 0x11090a
    ∃ u, Advances (returnBoundary initial) 6 t u ∧ Frame s u ∧ u.RIP = pc ∧
      u.regValue .rax = ((Operand.reg 7 : Operand 8).read t).setWidth 64 ∧
      AgreesExcept (Choice.components s) t u ∧ BodyAt w key v (j+6) pc (fun _ => False) := by
  intro pc
  let off : Nat := if y then 0x10734 else 0x10905
  let disp : BitVec 32 := if y then 0x8937 else 0x8766
  have within : off+5 < 118431 := by cases y <;> decide
  have code : Extracted.textBytes.toListFrom off 5 = encodeCallRel32 disp := by cases y <;> decide +kernel
  have target : branchTarget (Extracted.textAddress+BitVec.ofNat 64 off) 5 (disp.signExtend 64) = 0x119070 := by
    cases y <;> decide
  have ip : t.RIP = Extracted.textAddress+BitVec.ofNat 64 off := by cases y <;> exact rip
  have resume : Extracted.textAddress+BitVec.ofNat 64 off+5 = pc := by cases y <;> rfl
  have site : StackPush.Registered table (Extracted.textAddress+BitVec.ofNat 64 off) 0x119070 (.imm pc) := by
    cases y <;> exact StackPush.register rfl rfl rfl
  have p6 := choiceWithin image key v rc ep call machine valid fp src entered past toT pre.toCalleePre inside frame
    (by decide) (by decide) (by decide) off disp pc within code target ip resume site (by cases y <;> exact base)
  obtain ⟨u,run,frameU,ipU,value,kept⟩ := Choice.choice_call_exact pre.toCalleePre frame off disp within code target ip
  exact ⟨u,run,frameU,ipU.trans resume,value,kept,p6⟩

end ProvableZdr.Gate.CryptoBridge.P256Body.Sec1
