import ProvableZdr.Gate.CryptoBridge.Walk.ReadBeLimbCall
import ProvableZdr.Gate.CryptoBridge.Walk.ReadBeLimbTail

namespace ProvableZdr.Gate.CryptoBridge.P256Body
open Proof Proof.Crypto Spec Spec.Gate Prelude X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open P256.Proofs.Program
attribute [local instance] bodyBindings

private abbrev loadLimb : ScalarLoad := ⟨0x119131,5,.sib 4 none 0 (.d8 16),64,0⟩
private abbrev storeLimb : ScalarStore := ⟨0x119139,4,.sib 14 (some 15) 0 .none,64,.move (.reg 0)⟩

/-- Byte-swap the scratch word and write it to exactly the indexed limb in
the decoder's output. The final raw RIP selects the back edge or the loop exit. -/
theorem readBeLimbOutput {w : Wrapper} (image : (operation w).2.image = .p256) {args : (operation w).1}
    {h e ret state initial f g n m before b tick t u limb input}
    (v : EntryView e.after initial) (rc : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall (operation w).2.image e ret) (machine : MachineReady initial)
    (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (entry : Advances (returnBoundary initial) before initial b) (past : before ≤ tick)
    (pre : P256.Proofs.ReadBe.Pre b (returnBoundary initial))
    (stack : ∀ a, (Stack.region b 128).Contains a → p256Owned w e a)
    (out : ∀ a, (registerRegion b .rdx 32).Contains a → p256Owned w e a)
    (base : P256At image v (tick+32) 0x119131) (path : Advances (returnBoundary initial) tick initial t)
    (small : limb < 4)
    (returned : ∃ c, Advances (returnBoundary initial) 32 t c ∧ c.RIP = 0x119131 ∧ stackPtr c = P256.Proofs.ReadBe.frameBase b)
    (store : ∃ c, Advances (returnBoundary initial) 34 t c ∧ c.RIP = 0x119139 ∧
      c.regValue .r14 + c.regValue .r15 = b.regValue .rdx + BitVec.ofNat 64 (8*limb))
    (toEnd : Advances (returnBoundary initial) 40 t u) (doneState : P256.Proofs.ReadBe.LoopState b u input (limb+1)) :
    P256At image v (tick+40) (if limb+1 < 4 then 0x11914e else 0x119170) := by
  let key := p256Key image
  have loaded : P256At image v (tick+33) 0x119136 := by
    apply RegisterEffect.AtPC.loadCalleeSlot key v rc ep call machine valid fp src entry (by omega) pre.stack stack
      loadLimb (forWrapper image (fun body => loadLimb.Registered body)
        (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl)) base (offset := 56) _ (by decide) (by decide)
    intro r p k here
    obtain ⟨q,run,_,sp⟩ := returned
    have eq := RunResult.outOfFuel.inj (Option.some.inj (here.rawAdvances.1.symm.trans (path.trans run)))
    change stackPtr r + 16 = _
    rw [eq, sp, P256.Proofs.ReadBe.frameBase_add16]
    rfl
  have swapped : P256At image v (tick+34) 0x119139 := loaded.step key v rc ep call machine valid fp src
    (forWrapper image (fun body => RegisterEffect.Registered body _ _ .keep) (by check_register_row)) (fun _ h => h)
  have stored : P256At image v (tick+35) 0x11913d := by
    apply swapped.advance src
    intro r p k here i
    obtain ⟨raw,run,_,whereAt⟩ := store
    have eq := RunResult.outOfFuel.inj (Option.some.inj (here.rawAdvances.1.symm.trans (path.trans run)))
    subst raw
    have addr : storeLimb.addr r = b.regValue .rdx + BitVec.ofNat 64 (8*limb) := by
      change r.regValue .r14 + (r.regValue .r15 <<< (0 : Nat)) + 0 = _
      simpa [BitVec.shiftLeft_zero] using whereAt
    have write := pre.output_writable (offset := 8*limb) (len := 8) (by omega) (by decide)
    have readable := readable_of_grow write.toMemReadable (here.backedSince entry (by omega))
    have data : DataWritable r (storeLimb.addr r) 8 := addr ▸ ⟨readable.low,readable.mem,write.tables⟩
    have reg := forWrapper (key := key) image (fun body => storeLimb.Registered body)
      (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ (by decide) rfl)
    obtain ⟨_,_,_,_,cur⟩ := here.cursor src
    have ready := swapped.paired.2 here
    have rd : KeyReady (ScalarStore.Incoming storeLimb.op GuardOp.live) r p k :=
      ⟨ready.ram,ready.shadow,ready.kernel,fun f h => ready.flags f h.1,fun f h => ready.shadowFlags f h.1⟩
    obtain ⟨z,q,k',owned,after,held,_⟩ := ScalarStore.atDestination key v rc ep call machine valid fp src here reg
      (cur.fullCPU.rip.symm.trans (swapped.rip here)) rd rfl rfl (fun _ _ => trivial)
      data (fun _ hit => by
        obtain ⟨j,short,rfl⟩ := hit
        change j < 8 at short
        rw [addr,BitVec.add_assoc,← BitVec.ofNat_add]
        exact out _ (pre.output_contains (by omega))) i
    exact ⟨z,q,k',owned,after,held.rip⟩
  have counted := RegisterEffect.Sequence.run (tick := tick+35) key v rc ep call machine valid fp src
    (forWrapper image (fun body => RegisterEffect.Sequence body 4 _ _ _ _) readBeTailCounters) stored
  exact counted.guardTo key v rc ep call machine valid fp src
    (forWrapper image (fun body => GuardOp.Registered body _ (.branch (.conditional 4) 2 0x22))
      (GuardOp.register rfl ⟨by decide,by decide⟩ rfl rfl)) ⟨u,path.trans toEnd,doneState.rip⟩

end ProvableZdr.Gate.CryptoBridge.P256Body
