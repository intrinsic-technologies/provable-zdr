import ProvableZdr.Gate.CryptoBridge.Walk.PublicLimbs
import P256.Proofs.ReadBe.Finish
import P256.Proofs.PublicKeyWrapper.Compute.Tag.Decode

namespace ProvableZdr.Gate.CryptoBridge.P256Body
open Proof Proof.Crypto Spec Spec.Gate Prelude X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open P256.Proofs.Program
attribute [local instance] bodyBindings

/-- Pair the decoder's status path, six register restores and return to its
original caller. The target is read from the same callee's measured stack. -/
theorem readBeReturn {w : Wrapper} (image : (operation w).2.image = .p256) {args : (operation w).1}
    {h e ret state initial f g n m before b tick t duration input}
    (v : EntryView e.after initial) (rc : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall (operation w).2.image e ret) (machine : MachineReady initial)
    (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (entry : Advances (returnBoundary initial) before initial b) (past : before ≤ tick)
    (pre : P256.Proofs.ReadBe.Pre b (returnBoundary initial))
    (stack : ∀ a, (Stack.region b 128).Contains a → p256Owned w e a)
    (base : P256At image v tick 0x119170) (path : Advances (returnBoundary initial) tick initial t)
    (run : Advances (returnBoundary initial) duration b t) (last : P256.Proofs.ReadBe.LoopState b t input 4) :
    ∃ u, Advances (returnBoundary initial) 12 t u ∧ P256.Proofs.ReadBe.Result b u (returnBoundary initial) input ∧
      P256At image v (tick+12) (returnBoundary b).rip := by
  let key := p256Key image
  obtain ⟨u,branch,⟨q,toPop,_,popSP⟩,⟨z,toRet,_,_,retWord⟩,toNext,result⟩ :=
    P256.Proofs.ReadBe.finish_exact pre last ⟨duration,run⟩
  have p1 : P256At image v (tick+1) 0x119172 := base.step key v rc ep call machine valid fp src
    (forWrapper image (fun body => RegisterEffect.Registered body _ _ .keep) (by check_register_row)) (fun _ h => h)
  have p2 : P256At image v (tick+2) 0x119174 := p1.step key v rc ep call machine valid fp src
    (forWrapper image (fun body => RegisterEffect.Registered body _ _ .keep) (by check_register_row)) (fun _ h => h)
  have p3 : P256At image v (tick+3) 0x119177 := p2.step key v rc ep call machine valid fp src
    (forWrapper image (fun body => RegisterEffect.Registered body _ _ (.write GuardOp.live)) (by check_register_row)) (fun _ h => h)
  obtain ⟨a,four,ip⟩ := branch
  have p4 : P256At image v (tick+4) 0x119196 := p3.guardTo key v rc ep call machine valid fp src
    (forWrapper image (fun body => GuardOp.Registered body _ (.branch (.conditional 4) 2 0x1d))
      (GuardOp.register rfl ⟨by decide,by decide⟩ rfl rfl)) ⟨a,path.trans four,ip⟩
  have p5 : P256At image v (tick+5) 0x11919a := p4.step key v rc ep call machine valid fp src
    (forWrapper image (fun body => RegisterEffect.Registered body _ _ (.write (fun _ => True))) (by check_register_row)) (fun _ _ => trivial)
  have sp5 {r p k} (here : KeyReach (keyBodyTable w key) (p256Owned w e) (returnBoundary initial)
      v.watch initial (runnerRAM v) e.after (tick+5) r p k) : stackPtr r = stackPtr b - 48 := by
    have eq := RunResult.outOfFuel.inj (Option.some.inj (here.rawAdvances.1.symm.trans (path.trans toPop)))
    rw [eq,popSP]
  obtain ⟨p6,sp6⟩ := RegisterEffect.AtPC.popWithin (tick := tick+5) (depth := 40)
    key v rc ep call machine valid fp src entry (by omega) pre.stack stack p5
    (forWrapper image (fun body => StackPop.Registered body 0x11919a 1 3)
      (StackRow.register rfl rfl rfl)) sp5 (by decide)
  obtain ⟨p7,sp7⟩ := RegisterEffect.AtPC.popWithin (tick := tick+6) (depth := 32)
    key v rc ep call machine valid fp src entry (by omega) pre.stack stack p6
    (forWrapper image (fun body => StackPop.Registered body 0x11919b 2 12)
      (StackRow.register rfl rfl rfl)) sp6 (by decide)
  obtain ⟨p8,sp8⟩ := RegisterEffect.AtPC.popWithin (tick := tick+7) (depth := 24)
    key v rc ep call machine valid fp src entry (by omega) pre.stack stack p7
    (forWrapper image (fun body => StackPop.Registered body 0x11919d 2 13)
      (StackRow.register rfl rfl rfl)) sp7 (by decide)
  obtain ⟨p9,sp9⟩ := RegisterEffect.AtPC.popWithin (tick := tick+8) (depth := 16)
    key v rc ep call machine valid fp src entry (by omega) pre.stack stack p8
    (forWrapper image (fun body => StackPop.Registered body 0x11919f 2 14)
      (StackRow.register rfl rfl rfl)) sp8 (by decide)
  obtain ⟨p10,sp10⟩ := RegisterEffect.AtPC.popWithin (tick := tick+9) (depth := 8)
    key v rc ep call machine valid fp src entry (by omega) pre.stack stack p9
    (forWrapper image (fun body => StackPop.Registered body 0x1191a1 2 15)
      (StackRow.register rfl rfl rfl)) sp9 (by decide)
  obtain ⟨p11,sp11⟩ := RegisterEffect.AtPC.popWithin (tick := tick+10) (depth := 0)
    key v rc ep call machine valid fp src entry (by omega) pre.stack stack p10
    (forWrapper image (fun body => StackPop.Registered body 0x1191a3 1 5)
      (StackRow.register rfl rfl rfl)) sp10 (by decide)
  refine ⟨u,toNext,result,?_⟩
  apply RegisterEffect.AtPC.returnWithin (depth := 0) key v rc ep call machine valid fp src entry (by omega) pre.stack stack
    p11 (forWrapper image (fun body => ∃ row, body.lookup 0x1191a4 = some row ∧ row.bytes = [0xc3]) ⟨_,rfl,rfl⟩)
    _ (by decide) (inProgram_low pre.returnInProgram)
  intro r p k here
  have eq := RunResult.outOfFuel.inj (Option.some.inj (here.rawAdvances.1.symm.trans (path.trans toRet)))
  exact ⟨sp11 here,eq ▸ retWord⟩

/-- The public wrapper receives the decoded scalar from its exact ReadBe
invocation at step 258 and resumes at the return address 0x101e2c. -/
theorem publicDecoderReturn {h e ret state initial input f g n m}
    (v : EntryView e.after initial) (rc : Reached installed h e.before)
    (ep : Endpoint installed h e.before state) (call : CryptoCall .p256 e ret)
    (entry : e.after.RIP.toNat = publicOp.entry) (machine : MachineReady initial)
    (valid : publicOp.valid initial input) (obs : publicOp.observed e.after input) (fp : Footprint v .p256)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after) :
    ∃ b u, Advances (returnBoundary initial) 48 initial b ∧ P256.Proofs.PublicKeyWrapper.State initial b 352 ∧
      b.regValue .rdx = stackPtr initial - 176 ∧ (returnBoundary b).rip = 0x101e2c ∧ Advances (returnBoundary initial) 210 b u ∧
      P256.Proofs.ReadBe.Result b u (returnBoundary initial) input ∧ PublicAt v 258 0x101e2c := by
  obtain ⟨b,last,toB,stateB,pre,_,dest,retPC,ran,looped,head⟩ := publicLimbs v rc ep call entry machine valid obs fp src
  obtain ⟨u,delta,result,paired⟩ := readBeReturn (w := .publicKey) (tick := 246) rfl v rc ep call machine valid fp src
    toB (by decide) pre (fun _ hit => nestedStackInsideEntry .publicKey v (stackOfValid .publicKey valid) stateB.rsp (by decide) (by decide) hit)
    head (toB.trans ran) ran looped
  exact ⟨b,u,toB,stateB,dest,retPC,ran.trans delta,result,retPC ▸ paired⟩

/-- Pair the caller-visible decoder state with the actual prefix at the
instruction that receives the scalar's status and four limbs. -/
theorem publicDecoded {h e ret state initial input f g n m}
    (v : EntryView e.after initial) (rc : Reached installed h e.before)
    (ep : Endpoint installed h e.before state) (call : CryptoCall .p256 e ret)
    (entry : e.after.RIP.toNat = publicOp.entry) (machine : MachineReady initial)
    (valid : publicOp.valid initial input) (obs : publicOp.observed e.after input) (fp : Footprint v .p256)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after) :
    ∃ t, Advances (returnBoundary initial) 258 initial t ∧
      P256.Proofs.PublicKeyWrapper.Compute.Tag.DecodedState initial t input ∧ PublicAt v 258 0x101e2c := by
  obtain ⟨b,t,toB,stateB,dst,retPC,run,result,paired⟩ := publicDecoderReturn v rc ep call entry machine valid obs fp src
  exact ⟨t,toB.trans run,P256.Proofs.PublicKeyWrapper.Compute.Tag.decoded_of_readBe valid.choose_spec stateB result dst retPC obs.2.1,paired⟩

end ProvableZdr.Gate.CryptoBridge.P256Body
