import ProvableZdr.Gate.CryptoBridge.Walk.EqualLimb
import ProvableZdr.Gate.CryptoBridge.Walk.ConditionalMove
import ProvableZdr.Gate.Proof.Crypto.Hkdf.NestedReturn
import P256.Proofs.SecretKeyFromBytes.Scalar.Equal.Correct

namespace ProvableZdr.Gate.CryptoBridge.P256Body
open Proof Proof.Crypto Spec Spec.Gate X86 X86.Helpers X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.Bridge
open P256.Spec P256.Proofs.Program P256.Proofs.SecretKeyFromBytes.Scalar
attribute [local instance] bodyBindings

section
variable {w : Wrapper} (image : (operation w).2.image = .p256) {args : (operation w).1}
variable {h e ret state initial callee f g n m}
variable (v : EntryView e.after initial) (rc : Reached installed h e.before)
  (ep : Endpoint installed h e.before state) (call : CryptoCall (operation w).2.image e ret)
  (machine : MachineReady initial) (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
  (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)

include v rc ep call machine valid fp src in
theorem equalStartRows {tick live} (base : P256At image v tick 0x119270 live)
    (path : Advances (returnBoundary initial) tick initial callee) (pre : Equal.Pre callee (returnBoundary initial)) :
    ∃ t, Advances (returnBoundary initial) 8 callee t ∧ Equal.LoopState callee t (returnBoundary initial) 0 ∧
      P256At image v (tick+8) 0x119290 := by
  let key := p256Key image
  obtain ⟨t,⟨a,two,ipA⟩,⟨b,four,ipB⟩,eight,post⟩ := Equal.start_correct_exact pre
  have eq : P256At image v (tick+1) 0x119273 := base.step key v rc ep call machine valid fp src
    (forWrapper image (fun body => RegisterEffect.Registered body _ _ (.write (fun _ => True))) (by check_register_row)) (fun _ _ => trivial)
  have lengths : P256At image v (tick+2) 0x119275 := eq.guardTo key v rc ep call machine valid fp src
    (forWrapper image (fun body => GuardOp.Registered body _ (.branch (.conditional 5) 2 0x45))
      (GuardOp.register rfl ⟨by decide,by decide⟩ rfl rfl)) ⟨a,path.trans two,ipA⟩
  have test : P256At image v (tick+3) 0x119278 := lengths.step key v rc ep call machine valid fp src
    (forWrapper image (fun body => RegisterEffect.Registered body _ _ (.write GuardOp.live)) (by check_register_row)) (fun _ h => h)
  have nonzero : P256At image v (tick+4) 0x11927a := test.guardTo key v rc ep call machine valid fp src
    (forWrapper image (fun body => GuardOp.Registered body _ (.branch (.conditional 4) 2 0x4f))
      (GuardOp.register rfl ⟨by decide,by decide⟩ rfl rfl)) ⟨b,path.trans four,ipB⟩
  have ax : P256At image v (tick+5) 0x11927e := nonzero.step key v rc ep call machine valid fp src
    (forWrapper image (fun body => RegisterEffect.Registered body _ _ (.keep)) (by check_register_row)) (fun _ h => h)
  have idx : P256At image v (tick+6) 0x119281 := ax.step key v rc ep call machine valid fp src
    (forWrapper image (fun body => RegisterEffect.Registered body _ _ (.write GuardOp.live)) (by check_register_row)) (fun _ h => h)
  have cx : P256At image v (tick+7) 0x119283 := idx.step key v rc ep call machine valid fp src
    (forWrapper image (fun body => RegisterEffect.Registered body _ _ (.write GuardOp.live)) (by check_register_row)) (fun _ h => h)
  exact ⟨t,eight,post,cx.step key v rc ep call machine valid fp src
    (forWrapper image (fun body => RegisterEffect.Registered body _ _ (.keep)) (by check_register_row)) (fun _ h => h)⟩

include v rc ep call machine valid fp src in
theorem equalFinishAtRet {t tick} (base : P256At image v tick 0x1192aa)
    (path : Advances (returnBoundary initial) tick initial t) (pre : Equal.Pre callee (returnBoundary initial))
    (st : Equal.LoopState callee t (returnBoundary initial) 4)
    : P256At image v (tick+5) 0x1192b9 := by
  let key := p256Key image
  have cx : P256At image v (tick+1) 0x1192ad := base.step key v rc ep call machine valid fp src
    (forWrapper image (fun body => RegisterEffect.Registered body _ _ (.keep)) (by check_register_row)) (fun _ h => h)
  have ax : P256At image v (tick+2) 0x1192af := cx.step key v rc ep call machine valid fp src
    (forWrapper image (fun body => RegisterEffect.Registered body _ _ (.write GuardOp.live)) (by check_register_row)) (fun _ h => h)
  have dx : P256At image v (tick+3) 0x1192b3 := ax.step key v rc ep call machine valid fp src
    (forWrapper image (fun body => RegisterEffect.Registered body _ _ (.keep)) (by check_register_row)) (fun _ h => h)
  have xor : P256At image v (tick+4) 0x1192b6 := dx.step key v rc ep call machine valid fp src
    (forWrapper image (fun body => RegisterEffect.Registered body _ _ (.write GuardOp.live)) (by check_register_row)) (fun _ h => h)
  have cmov : P256At image v (tick+5) 0x1192b9 := by
    have rows := forWrapper (key := key) image
      (fun {text} body => ∃ row : LinkedRule text, body.lookup 0x1192b6 = some row ∧
        ScalarStore.ordinaryTag row = true ∧
        (row.ramGuard,row.guard) = (fun r => r.RIP = 0x1192b6,fun k => k.RIP = 0x1192b6) ∧
        (row.ramEffect,row.effect) =
          (Lift.atFlags (condHolds 4) (cmovR32R32Effect 0x1192b6 3 0 2),
           Lift.atFlags (condHolds 4) (cmovR32R32Effect 0x1192b6 3 0 2)) ∧
        (refusalFree row.bytes && decide (0 < row.bytes.length ∧ row.bytes.length ≤ 15)) = true)
      ⟨_,rfl,rfl,rfl,rfl,rfl⟩
    obtain ⟨row,found,tag,guards,effects,encoding⟩ := rows
    exact xor.conditionalMove32 key v rc ep call machine valid fp src
      (cc := 4) (dst := 0) (source := 2) found tag guards effects (by decide) encoding
  exact cmov

include v rc ep call machine valid fp src in
theorem equalFinishRows {t tick depth returnPC} (base : P256At image v tick 0x1192aa)
    (path : Advances (returnBoundary initial) tick initial t) (pre : Equal.Pre callee (returnBoundary initial))
    (st : Equal.LoopState callee t (returnBoundary initial) 4)
    (sp : stackPtr callee = stackPtr initial - BitVec.ofNat 64 (depth+8))
    (top : (returnBoundary callee).rip = returnPC) (fit : depth+8 ≤ w.stackBudget)
    (low : returnPC.toNat < 2^32) :
    P256At image v (tick+6) returnPC := by
  let key := p256Key image
  obtain ⟨u,⟨z,five,retIP,retSP,retTop⟩,six,post,_⟩ := Equal.finish_exact pre st.toStage
    (by simpa using st.rip) st.accumulator
  have cmov := equalFinishAtRet image v rc ep call machine valid fp src base path pre st
  have atRet := path.trans five
  have located : StackPush.Located (keyBodyTable w key) (p256Owned w e) _ _ _ _ _ (tick+5) GuardOp.live 0x1192b9 (depth+8) :=
    ⟨cmov.paired,fun here => by
      have eq := RunResult.outOfFuel.inj (Option.some.inj (here.rawAdvances.1.symm.trans atRet))
      rw [eq]
      exact ⟨retIP,retSP.trans sp⟩⟩
  have doneRows := HkdfRows.nestedReturn (depth := depth) key v rc ep call machine valid fp src located
    fit (forWrapper image (fun body => ∃ row, body.lookup 0x1192b9 = some row ∧ row.bytes = [0xc3])
      ⟨_,rfl,rfl⟩) (fun here => by
      have eq := RunResult.outOfFuel.inj (Option.some.inj (here.rawAdvances.1.symm.trans atRet))
      rw [eq,retTop,top]
      exact low) (path.trans six) (post.rip.trans top) (by
        have h : stackPtr u = stackPtr callee+8 := post.rsp
        rw [h, sp, BitVec.ofNat_add, ← BitVec.sub_sub]
        exact BitVec.sub_add_cancel _ _)
  exact ⟨doneRows.paired, fun here => (doneRows.position here).1⟩

end
end ProvableZdr.Gate.CryptoBridge.P256Body
