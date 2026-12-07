import ProvableZdr.Gate.CryptoBridge.Walk.PublicLoopEntry
import ProvableZdr.Gate.CryptoBridge.Walk.ReadBeLimbCopy
import ProvableZdr.Gate.CryptoBridge.Walk.ReadBeLimbOutput
import ProvableZdr.Gate.CryptoBridge.Walk.StackArguments

namespace ProvableZdr.Gate.CryptoBridge.P256Body
open Proof Proof.Crypto Spec Spec.Gate Prelude X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open P256.Proofs.Program
attribute [local instance] bodyBindings

/-- The decoder consumes exactly four 40-step limb copies. Its selected raw
checkpoint and the interleaved instruction prefixes share the same decoder entry. -/
theorem readBeLimbs {w : Wrapper} (image : (operation w).2.image = .p256) {args : (operation w).1}
    {h e ret state initial f g n m before b tick start bytes}
    (v : EntryView e.after initial) (rc : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall (operation w).2.image e ret) (machine : MachineReady initial)
    (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (entry : Advances (returnBoundary initial) before initial b) (past : before ≤ tick)
    (pre : P256.Proofs.ReadBe.Pre b (returnBoundary initial)) (input : v.Covers (registerRegion b .rdi 32))
    (stack : ∀ a, (Stack.region b 128).Contains a → p256Owned w e a)
    (out : ∀ a, (registerRegion b .rdx 32).Contains a → p256Owned w e a)
    (head : P256At image v tick 0x11914e) (path : Advances (returnBoundary initial) tick initial start)
    (zero : P256.Proofs.ReadBe.LoopState b start bytes 0) :
    ∃ last, Advances (returnBoundary initial) 160 start last ∧ P256.Proofs.ReadBe.LoopState b last bytes 4 ∧
      P256At image v (tick+160) 0x119170 := by
  have run (limb : Nat) (limit : limb ≤ 4) : ∃ t, Advances (returnBoundary initial) (40*limb) start t ∧
      P256.Proofs.ReadBe.LoopState b t bytes limb ∧
      P256At image v (tick+40*limb) (if limb < 4 then 0x11914e else 0x119170) := by
    induction limb with
    | zero => exact ⟨start,(advances_zero _ _ _).mpr rfl,zero,by simpa using head⟩
    | succ limb ih =>
      have small : limb < 4 := by omega
      obtain ⟨t,prior,current,here⟩ := ih (by omega)
      simp only [small,ite_true] at here
      obtain ⟨u,marks,returned,store,delta,next⟩ := P256.Proofs.ReadBe.loop_step_exact pre current small
      have atHead := path.trans prior
      have called := readBeLimbCall image v rc ep call machine valid fp src entry (by omega) pre stack here atHead marks
      have copied := readBeLimbCopy image v rc ep call machine valid fp src entry (by omega) pre input stack called atHead marks
      have written := readBeLimbOutput image v rc ep call machine valid fp src entry (by omega) pre stack out
        copied atHead small returned store delta next
      exact ⟨u,by simpa only [Nat.mul_succ] using prior.trans delta,next,
        by simpa only [Nat.mul_succ,Nat.add_assoc] using written⟩
  exact run 4 (by decide)

/-- Pair the public-key wrapper through all 32 scalar bytes and all four
eight-byte writes, at the decoder's finishing branch on step 246. -/
theorem publicLimbs {h e ret state initial input f g n m}
    (v : EntryView e.after initial) (rc : Reached installed h e.before)
    (ep : Endpoint installed h e.before state) (call : CryptoCall .p256 e ret)
    (entry : e.after.RIP.toNat = publicOp.entry) (machine : MachineReady initial)
    (valid : publicOp.valid initial input) (obs : publicOp.observed e.after input) (fp : Footprint v .p256)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after) :
    ∃ b last, Advances (returnBoundary initial) 48 initial b ∧ P256.Proofs.PublicKeyWrapper.State initial b 352 ∧
      P256.Proofs.ReadBe.Pre b (returnBoundary initial) ∧ b.regValue .rdi = stackPtr initial - 208 ∧
      b.regValue .rdx = stackPtr initial - 176 ∧ (returnBoundary b).rip = 0x101e2c ∧
      Advances (returnBoundary initial) 198 b last ∧ P256.Proofs.ReadBe.LoopState b last input 4 ∧
      PublicAt v 246 0x119170 := by
  obtain ⟨b,t,toB,stateB,pre,source,dest,retPC,delta,zero,head⟩ := publicLoopEntry v rc ep call entry machine valid obs fp src
  have outer := stackOfValid .publicKey valid
  have stack : ∀ a, (Stack.region b 128).Contains a → p256Owned .publicKey e a :=
    fun _ hit => nestedStackInsideEntry .publicKey v outer stateB.rsp (by decide) (by decide) hit
  have out : ∀ a, (registerRegion b .rdx 32).Contains a → p256Owned .publicKey e a := by
    intro a hit
    have slot : (MemoryRegion.mk (stackPtr initial - 176).toNat 32).Contains a := by
      change (MemoryRegion.mk (b.regValue .rdx).toNat 32).Contains a at hit
      rwa [dest] at hit
    exact stackArgumentInside (off := 176) .publicKey v call outer dest (by decide) (by decide) hit
  have cover : v.Covers (registerRegion b .rdi 32) := by
    intro j
    have short : j.val < 32 := j.isLt
    change v.watch (BitVec.ofNat 64 ((b.regValue .rdi).toNat + j.val))
    rw [source,BitVec.ofNat_add,BitVec.ofNat_toNat,BitVec.setWidth_eq]
    apply ScalarStore.watchFootprint fp src (keyResidentAtCall .publicKey v rc ep call fp)
    · have low : (stackPtr initial - 208).toNat + 32 < 2^32 :=
        stack_buffer_bounded outer (offset := 208) (len := 32) (by decide) (by decide)
      have val : (BitVec.ofNat 64 j.val).toNat = j.val := Nat.mod_eq_of_lt (by omega)
      rw [BitVec.toNat_add_of_lt (by rw [val]; omega),val]
      omega
    · exact stackBytesInside .publicKey v call outer (offset := 208) (bytes := 32)
        (by decide) (by decide) ⟨j.val,short,rfl⟩
  obtain ⟨last,limbs,final,paired⟩ := readBeLimbs (w := .publicKey) (tick := 86) rfl v rc ep call machine valid fp src
    toB (by decide) pre cover stack out head (toB.trans delta) zero
  exact ⟨b,last,toB,stateB,pre,source,dest,retPC,delta.trans limbs,final,paired⟩

end ProvableZdr.Gate.CryptoBridge.P256Body
