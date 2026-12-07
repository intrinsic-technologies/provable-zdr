import P256.Proofs.EcdhWrapper.Nonzero.Choice
import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.Input
import ProvableZdr.Gate.CryptoBridge.Walk.ReadBeFinish
import ProvableZdr.Gate.CryptoBridge.Walk.StackPreservation

namespace ProvableZdr.Gate.CryptoBridge.P256Body
open Proof Proof.Crypto Spec Spec.Gate X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open Prelude P256.Proofs.Program P256.Proofs.EcdhWrapper
open P256.Spec.Program P256.Spec.Program.Routines
attribute [local instance] bodyBindings

private abbrev byteStore : ScalarStore := ⟨0x119074,4,.sib 4 none 0 .none,8,.move (.reg 7)⟩
private abbrev byteLoad : ScalarLoad := ⟨0x119078,4,.sib 4 none 0 .none,8,0⟩

/-- Pair the measured Choice CALL at either status check, including its
one-byte stack scratch, the reload and the nested RET. -/
theorem ecdh_choice_at_depth {h e ret state initial input t tick f g n m live}
    (v : EntryView e.after initial) (rc : Reached installed h e.before)
    (ep : Endpoint installed h e.before state) (call : CryptoCall .p256 e ret)
    (machine : MachineReady initial) (valid : ecdhOp.valid initial input) (fp : Footprint v .p256)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (depth : Nat) (fits : depth+9 ≤ 4104) (alignment : depth%8=0)
    (offset : Nat) (disp : BitVec 32) (within : offset+5 < 118431)
    (encoding : Extracted.textBytes.toListFrom offset 5 = encodeCallRel32 disp)
    (target : branchTarget (Extracted.textAddress + BitVec.ofNat 64 offset) 5 (disp.signExtend 64) = 0x119070)
    (row : StackPush.Registered table (Extracted.textAddress+BitVec.ofNat 64 offset) 0x119070
      (.imm (Extracted.textAddress+BitVec.ofNat 64 offset+5)))
    (base : EcdhAt v tick (Extracted.textAddress+BitVec.ofNat 64 offset) live)
    (path : Advances (returnBoundary initial) tick initial t) (ready : ReadyToStep t) (loaded : ProgramLoaded t)
    (grow : ∀ a : BitVec 64, (initial.external[a]?).isSome → (t.external[a]?).isSome)
    (rsp : stackPtr t = stackPtr initial-BitVec.ofNat 64 depth)
    (rip : t.RIP = Extracted.textAddress+BitVec.ofNat 64 offset) :
    ∃ u, Advances (returnBoundary initial) 6 t u ∧ ReadyToStep u ∧
      u.RIP = Extracted.textAddress+BitVec.ofNat 64 offset+5#64 ∧ stackPtr u = stackPtr t ∧
      u.regValue .rax = ((Operand.reg 7 : Operand 8).read t).setWidth 64 ∧
      AgreesExcept [.reg 0,.reg 4,.flags,.rip,.mem (stackPtr initial-BitVec.ofNat 64 (depth+8)) 8,.mem (stackPtr initial-BitVec.ofNat 64 (depth+9)) 1] t u ∧
      EcdhAt v (tick+6) (Extracted.textAddress+BitVec.ofNat 64 offset+5) := by
  let pc : BitVec 64 := Extracted.textAddress + BitVec.ofNat 64 offset
  have key : (operation .ecdh).2.image ≠ .aesGcm := by decide
  have pages : (Stack.region initial 4104).Avoids InPageTables := by
    obtain ⟨_,raw⟩ := valid
    exact fun a hit inTable => call_stack_avoids raw a hit (.inr inTable)
  obtain ⟨u, ⟨c, toCall, calleeSP, returnWord, marks⟩, run, result, targetIP, preserved, value, frame⟩ :=
    Nonzero.choice_at_depth valid.choose_spec (outer_boundary valid.choose_spec machine.2 machine.1) ready loaded grow depth fits alignment offset disp within encoding target rip rsp
  have atCallee := path.trans toCall
  have located : StackPush.Located table _ _ _ _ _ _ tick live pc depth :=
    ⟨base.paired,fun here => by
      have eq := RunResult.outOfFuel.inj (Option.some.inj (here.rawAdvances.1.symm.trans path))
      rw [eq]
      exact ⟨rip,rsp⟩⟩
  have pushed := located.push key v rc ep call machine valid fp src row pages (show depth+8 ≤ 4104 by omega) alignment
  have head : EcdhAt v (tick+1) 0x119070 live := ⟨pushed.paired,fun here => (pushed.position here).1⟩
  have sub : EcdhAt v (tick+2) 0x119074 := head.step key v rc ep call machine valid fp src
    (action := .write (fun _ => True)) (by check_register_row) (fun _ _ => trivial)
  obtain ⟨slot, toSlot, slotIP, slotSP⟩ := marks.byteSlot
  have atSlot := atCallee.trans toSlot
  have allocated : StackPush.Located table _ _ _ _ _ _ (tick+2) GuardOp.live 0x119074 (depth+9) :=
    ⟨sub.paired,fun here => by
      have eq := RunResult.outOfFuel.inj (Option.some.inj (here.rawAdvances.1.symm.trans atSlot))
      rw [eq]
      exact ⟨slotIP,by
        rw [slotSP,calleeSP,BitVec.sub_sub,show depth+9=depth+8+1 by omega,BitVec.ofNat_add (depth+8) 1]; rfl⟩⟩
  have store : EcdhAt v (tick+3) 0x119078 := by
    refine RegisterEffect.AtPC.stackMoveWritable key v rc ep call machine valid fp src byteStore sub
      (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ (by decide) rfl) rfl (offset := depth+9) ?_ ?_ fits (by change 1 ≤ depth+9; omega)
    · intro r p k here
      have eq : byteStore.addr r = stackPtr r := BitVec.add_zero _
      exact eq.trans (allocated.position here).2
    · apply stack_sub_writable (stackOfValid .ecdh valid) pages (offset := depth+9) (len := 1) fits (by omega) (by decide)
      have h := Nat.mod_lt (stackPtr initial - BitVec.ofNat 64 (depth+9)).toNat (by decide : 0 < 4096)
      change _ + 1 ≤ 4096
      omega
  have keep : RegisterEffect.PreservesStack table 0x119074 := ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩
  have saved := store.withStack src allocated keep
  have loaded := RegisterEffect.AtPC.stackLoadAtDepth key v rc ep call machine valid fp src byteLoad
    (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) saved (displacement := 0) (offset := depth+9)
    (fun _ => rfl) rfl (by decide) fits (by change 1 ≤ depth+9+8; omega)
  have beforeAdd : EcdhAt v (tick+4) 0x11907c := ⟨loaded.paired,fun here => (loaded.position here).1⟩
  have added : EcdhAt v (tick+5) 0x119080 := beforeAdd.step key v rc ep call machine valid fp src
    (action := .write (fun _ => True)) (by check_register_row) (fun _ _ => trivial)
  obtain ⟨z,toRet,retIP,sp,top⟩ := marks.beforeRet
  have atRet := atCallee.trans toRet
  have pop : StackPush.Located table _ _ _ _ _ _ (tick+5) GuardOp.live 0x119080 (depth+8) :=
    ⟨added.paired,fun here => by
      have eq := RunResult.outOfFuel.inj (Option.some.inj (here.rawAdvances.1.symm.trans atRet))
      rw [eq]
      exact ⟨retIP,sp.trans calleeSP⟩⟩
  have low : (pc+5#64).toNat < 2^32 := by
    apply inProgram_low
    have inRange := inProgram_of_textOffset (offset+5) within
    rw [BitVec.ofNat_add, ← BitVec.add_assoc] at inRange
    exact inRange
  have finished := HkdfRows.nestedReturn (depth := depth) key v rc ep call machine valid fp src pop
    (show depth+8 ≤ 4104 by omega) ⟨_,rfl,rfl⟩ (fun here => by
      have eq := RunResult.outOfFuel.inj (Option.some.inj (here.rawAdvances.1.symm.trans atRet))
      rw [eq,top,returnWord]
      exact low) (path.trans run) targetIP (preserved.trans rsp)
  exact ⟨u,run,result,targetIP,preserved,value,frame,finished.paired,fun here => (finished.position here).1⟩

end ProvableZdr.Gate.CryptoBridge.P256Body
