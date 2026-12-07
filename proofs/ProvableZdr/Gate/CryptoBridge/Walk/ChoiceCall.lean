import ProvableZdr.Gate.CryptoBridge.Walk.P256At
import ProvableZdr.Gate.CryptoBridge.Walk.StackLoad
import ProvableZdr.Gate.CryptoBridge.Walk.StackPreservation
import ProvableZdr.Gate.CryptoBridge.Walk.StackStore
import ProvableZdr.Gate.Proof.Crypto.Hkdf.NestedReturn
import P256.Proofs.SecretKeyFromBytes.Choice

namespace ProvableZdr.Gate.CryptoBridge.P256Body
open Proof Proof.Crypto Spec Spec.Gate Prelude X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open P256.Proofs.Program P256.Spec.Program.Routines
attribute [local instance] bodyBindings

private abbrev saveByte : ScalarStore := ⟨0x119074,4,.sib 4 none 0 .none,8,.move (.reg 7)⟩
private abbrev loadByte : ScalarLoad := ⟨0x119078,4,.sib 4 none 0 .none,8,0⟩

/-- Pair the CALL, one-byte stack store and reload, stack adjustment and
RET of the common choice helper. The caller supplies its active stack depth. -/
theorem choiceRows {w : Wrapper} (image : (operation w).2.image = .p256) {args : (operation w).1}
    {h e ret state initial f g n m tick depth pc t c u} (v : EntryView e.after initial)
    (rc : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall (operation w).2.image e ret) (machine : MachineReady initial)
    (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (row : StackPush.Registered table pc 0x119070 (.imm (pc+5)))
    (pages : (Stack.region initial w.stackBudget).Avoids InPageTables)
    (fits : depth+9 ≤ w.stackBudget) (aligned : depth % 8 = 0) (low : (pc+5).toNat < 2^32)
    (start : P256At image v tick pc) (path : Advances (returnBoundary initial) tick initial t)
    (ip : t.RIP = pc) (sp : stackPtr t = stackPtr initial - BitVec.ofNat 64 depth)
    (push : Advances (returnBoundary initial) 1 t c)
    (calleeSP : stackPtr c = stackPtr initial - BitVec.ofNat 64 (depth+8))
    (word : stackTop c = pc+5) (marks : P256.Proofs.SecretKeyFromBytes.ChoicePositions (returnBoundary initial) c)
    (run : Advances (returnBoundary initial) 6 t u) (target : u.RIP = pc + BitVec.ofNat 64 5)
    (restored : stackPtr u = stackPtr initial - BitVec.ofNat 64 depth) :
    P256At image v (tick+6) (pc+5) := by
  let key := p256Key image
  have frame : StackPush.Located (keyBodyTable w key) (p256Owned w e) _ _ _ _ _ tick GuardOp.live pc depth :=
    ⟨start.paired,fun here => by
      have eq := RunResult.outOfFuel.inj (Option.some.inj (here.rawAdvances.1.symm.trans path))
      rw [eq]
      exact ⟨ip,sp⟩⟩
  have pushed := frame.push key v rc ep call machine valid fp src
    (forWrapper image (fun body => StackPush.Registered body pc 0x119070 (.imm (pc+5))) row)
    pages (by omega) aligned
  have head : P256At image v (tick+1) 0x119070 := ⟨pushed.paired,fun here => (pushed.position here).1⟩
  have sub : P256At image v (tick+2) 0x119074 := head.step key v rc ep call machine valid fp src
    (forWrapper image (fun body => RegisterEffect.Registered body _ _ (.write (fun _ => True)))
      (by check_register_row)) (fun _ _ => trivial)
  obtain ⟨slot,toSlot,slotIP,slotSP⟩ := marks.byteSlot
  have atSlot := (path.trans push).trans toSlot
  have allocated : StackPush.Located (keyBodyTable w key) (p256Owned w e) _ _ _ _ _
      (tick+2) GuardOp.live 0x119074 (depth+9) :=
    ⟨sub.paired,fun here => by
      have eq := RunResult.outOfFuel.inj (Option.some.inj (here.rawAdvances.1.symm.trans atSlot))
      rw [eq]
      refine ⟨slotIP,?_⟩
      rw [slotSP,calleeSP,BitVec.sub_sub]
      change stackPtr initial - (BitVec.ofNat 64 (depth+8) + BitVec.ofNat 64 1) = _
      rw [← BitVec.ofNat_add]⟩
  have stored : P256At image v (tick+3) 0x119078 := by
    refine RegisterEffect.AtPC.stackMoveWritable key v rc ep call machine valid fp src saveByte sub
      (forWrapper image (fun body => saveByte.Registered body) (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ (by decide) rfl))
      rfl (offset := depth+9) ?_ ?_ fits (by change 1 ≤ depth+9; omega)
    · intro r p k here
      exact (BitVec.add_zero (stackPtr r)).trans (allocated.position here).2
    · apply stack_sub_writable (stackOfValid w valid) pages fits (by simp only [saveByte]; omega) (by decide)
      have bound := Nat.mod_lt (stackPtr initial - BitVec.ofNat 64 (depth+9)).toNat (by decide : 0 < 4096)
      change _ + 1 ≤ 4096
      omega
  have kept := forWrapper (key := key) image (fun body => RegisterEffect.PreservesStack body 0x119074)
    ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩
  have saved := stored.withStack src allocated kept
  have loaded := RegisterEffect.AtPC.stackLoadAtDepth key v rc ep call machine valid fp src loadByte
    (forWrapper image (fun body => loadByte.Registered body) (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl))
    saved (displacement := 0) (offset := depth+9) (fun _ => rfl) rfl (by decide) fits (by change 1 ≤ depth+9+8; omega)
  have beforeAdd : P256At image v (tick+4) 0x11907c := ⟨loaded.paired,fun here => (loaded.position here).1⟩
  have added : P256At image v (tick+5) 0x119080 := beforeAdd.step key v rc ep call machine valid fp src
    (forWrapper image (fun body => RegisterEffect.Registered body _ _ (.write (fun _ => True)))
      (by check_register_row)) (fun _ _ => trivial)
  obtain ⟨z,toRet,retIP,zsp,top⟩ := marks.beforeRet
  have atRet := (path.trans push).trans toRet
  have pop : StackPush.Located (keyBodyTable w key) (p256Owned w e) _ _ _ _ _
      (tick+5) GuardOp.live 0x119080 (depth+8) :=
    ⟨added.paired,fun here => by
      have eq := RunResult.outOfFuel.inj (Option.some.inj (here.rawAdvances.1.symm.trans atRet))
      rw [eq]
      exact ⟨retIP,zsp.trans calleeSP⟩⟩
  have done := HkdfRows.nestedReturn (depth := depth) key v rc ep call machine valid fp src pop (by omega)
    (forWrapper image (fun body => ∃ row, body.lookup 0x119080 = some row ∧ row.bytes = [0xc3]) ⟨_,rfl,rfl⟩)
    (fun here => by
      have eq := RunResult.outOfFuel.inj (Option.some.inj (here.rawAdvances.1.symm.trans atRet))
      rw [eq,top,word]
      exact low) (path.trans run) target restored
  refine ⟨?_, ?_⟩
  · simpa [Nat.add_assoc] using done.paired
  · intro r p k here
    simpa [Nat.add_assoc] using (done.position here).1

end ProvableZdr.Gate.CryptoBridge.P256Body
