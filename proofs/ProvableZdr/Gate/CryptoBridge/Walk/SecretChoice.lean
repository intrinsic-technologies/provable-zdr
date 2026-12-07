import P256.Proofs.SecretKeyFromBytes.Scalar.Finish.Choice
import ProvableZdr.Gate.CryptoBridge.Walk.ReadBeFinish
import ProvableZdr.Gate.CryptoBridge.Walk.StackPreservation

namespace ProvableZdr.Gate.CryptoBridge.P256Body
open Proof Proof.Crypto Spec Spec.Gate X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open Prelude P256.Proofs.Program P256.Proofs.SecretKeyFromBytes.Scalar
open P256.Spec.Program P256.Spec.Program.Routines
attribute [local instance] bodyBindings

private abbrev byteStore : ScalarStore := ⟨0x119074,4,.sib 4 none 0 .none,8,.move (.reg 7)⟩
private abbrev byteLoad : ScalarLoad := ⟨0x119078,4,.sib 4 none 0 .none,8,0⟩

/-- Pair the measured Choice CALL at either status check, including its
one-byte stack scratch, the reload and the nested RET. -/
theorem secret_choice_call {h e ret state initial input t tick f g n m}
    (v : EntryView e.after initial) (rc : Reached installed h e.before)
    (ep : Endpoint installed h e.before state) (call : CryptoCall .p256 e ret)
    (machine : MachineReady initial) (valid : secretOp.valid initial input) (fp : Footprint v .p256)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (offset : Nat) (disp : BitVec 32) (within : offset+5 < 118431)
    (encoding : Extracted.textBytes.toListFrom offset 5 = encodeCallRel32 disp)
    (target : branchTarget (Extracted.textAddress + BitVec.ofNat 64 offset) 5 (disp.signExtend 64) = 0x119070)
    (row : StackPush.Registered table (Extracted.textAddress+BitVec.ofNat 64 offset) 0x119070
      (.imm (Extracted.textAddress+BitVec.ofNat 64 offset+5)))
    (base : SecretAt v tick (Extracted.textAddress+BitVec.ofNat 64 offset))
    (path : Advances (returnBoundary initial) tick initial t) (stage : Finish.Stage initial t)
    (rip : t.RIP = Extracted.textAddress+BitVec.ofNat 64 offset) :
    ∃ u, Advances (returnBoundary initial) 6 t u ∧ Finish.Stage initial u ∧
      u.RIP = Extracted.textAddress+BitVec.ofNat 64 offset+5#64 ∧
      u.regValue .rax = ((Operand.reg 7 : Operand 8).read t).setWidth 64 ∧
      AgreesExcept (Finish.choiceClobbers initial) t u ∧
      SecretAt v (tick+6) (Extracted.textAddress+BitVec.ofNat 64 offset+5) := by
  let pc : BitVec 64 := Extracted.textAddress + BitVec.ofNat 64 offset
  have key : (operation .secretKey).2.image ≠ .aesGcm := by decide
  have pages : (Stack.region initial 560).Avoids InPageTables := by
    obtain ⟨_,raw⟩ := valid
    exact fun a hit inTable => call_stack_avoids raw a hit (.inr inTable)
  obtain ⟨u, ⟨c, toCall, calleeSP, returnWord, marks⟩, run, result, targetIP, value, frame⟩ :=
    Finish.choice_call_exact valid machine.1 machine.2 stage offset disp within encoding target rip
  have atCallee := path.trans toCall
  have located : StackPush.Located table _ _ _ _ _ _ tick GuardOp.live pc 216 :=
    ⟨base.paired,fun here => by
      have eq := RunResult.outOfFuel.inj (Option.some.inj (here.rawAdvances.1.symm.trans path))
      rw [eq]
      exact ⟨rip,stage.rsp⟩⟩
  have pushed := located.push key v rc ep call machine valid fp src row pages (by decide) (by decide)
  have head : SecretAt v (tick+1) 0x119070 := ⟨pushed.paired,fun here => (pushed.position here).1⟩
  have sub : SecretAt v (tick+2) 0x119074 := head.step key v rc ep call machine valid fp src
    (action := .write (fun _ => True)) (by check_register_row) (fun _ _ => trivial)
  obtain ⟨slot, toSlot, slotIP, slotSP⟩ := marks.byteSlot
  have atSlot := atCallee.trans toSlot
  have allocated : StackPush.Located table _ _ _ _ _ _ (tick+2) GuardOp.live 0x119074 225 :=
    ⟨sub.paired,fun here => by
      have eq := RunResult.outOfFuel.inj (Option.some.inj (here.rawAdvances.1.symm.trans atSlot))
      rw [eq]
      exact ⟨slotIP,by rw [slotSP, calleeSP, BitVec.sub_sub]; rfl⟩⟩
  have store : SecretAt v (tick+3) 0x119078 := by
    refine RegisterEffect.AtPC.stackMoveWritable key v rc ep call machine valid fp src byteStore sub
      (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ (by decide) rfl) rfl (offset := 225) ?_ ?_ (by decide) (by decide)
    · intro r p k here
      have eq : byteStore.addr r = stackPtr r := BitVec.add_zero _
      exact eq.trans (allocated.position here).2
    · apply stack_sub_writable (stackOfValid .secretKey valid) pages (by decide) (by decide) (by decide)
      have h := Nat.mod_lt (stackPtr initial - BitVec.ofNat 64 225).toNat (by decide : 0 < 4096)
      change _ + 1 ≤ 4096
      omega
  have keep : RegisterEffect.PreservesStack table 0x119074 := ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩
  have saved := store.withStack src allocated keep
  have loaded := RegisterEffect.AtPC.stackLoadAtDepth key v rc ep call machine valid fp src byteLoad
    (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) saved (displacement := 0) (offset := 225)
    (fun _ => rfl) rfl (by decide) (by decide) (by decide)
  have beforeAdd : SecretAt v (tick+4) 0x11907c := ⟨loaded.paired,fun here => (loaded.position here).1⟩
  have added : SecretAt v (tick+5) 0x119080 := beforeAdd.step key v rc ep call machine valid fp src
    (action := .write (fun _ => True)) (by check_register_row) (fun _ _ => trivial)
  obtain ⟨z,toRet,retIP,sp,top⟩ := marks.beforeRet
  have atRet := atCallee.trans toRet
  have pop : StackPush.Located table _ _ _ _ _ _ (tick+5) GuardOp.live 0x119080 224 :=
    ⟨added.paired,fun here => by
      have eq := RunResult.outOfFuel.inj (Option.some.inj (here.rawAdvances.1.symm.trans atRet))
      rw [eq]
      exact ⟨retIP,sp.trans calleeSP⟩⟩
  have low : (pc+5#64).toNat < 2^32 := by
    apply inProgram_low
    have inRange := inProgram_of_textOffset (offset+5) within
    rw [BitVec.ofNat_add, ← BitVec.add_assoc] at inRange
    exact inRange
  have finished := HkdfRows.nestedReturn (depth := 216) key v rc ep call machine valid fp src pop
    (by decide) ⟨_,rfl,rfl⟩ (fun here => by
      have eq := RunResult.outOfFuel.inj (Option.some.inj (here.rawAdvances.1.symm.trans atRet))
      rw [eq,top,returnWord]
      exact low) (path.trans run) targetIP result.rsp
  exact ⟨u,run,result,targetIP,value,frame,finished.paired,fun here => (finished.position here).1⟩

end ProvableZdr.Gate.CryptoBridge.P256Body
