import P256.Proofs.ReadBe.Finish
import ProvableZdr.Gate.CryptoBridge.Walk.ReadBeLimb
import ProvableZdr.Gate.Proof.Crypto.Hkdf.NestedReturn

namespace ProvableZdr.Gate.CryptoBridge.P256Body
open Proof Proof.Crypto Spec Spec.Gate X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open Prelude P256.Proofs.Program
attribute [local instance] bodyBindings

/-- Execute the decoder's status branch, release the local frame, restore
its six saved registers and return to the measured scalar decoder. -/
theorem readBe_finish {h e ret state initial input b t tick f g n m}
    (v : EntryView e.after initial) (rc : Reached installed h e.before)
    (ep : Endpoint installed h e.before state) (call : CryptoCall .p256 e ret)
    (machine : MachineReady initial) (valid : secretOp.valid initial input) (fp : Footprint v .p256)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (base : SecretAt v tick 0x119170) (path : Advances (returnBoundary initial) tick initial t)
    (pre : P256.Proofs.ReadBe.Pre b (returnBoundary initial)) (rsp : stackPtr b = stackPtr initial - 224)
    (retPC : (returnBoundary b).rip = 0x101ae5) (loopState : P256.Proofs.ReadBe.LoopState b t input 4)
    (raw : ∃ fuel, Advances (returnBoundary initial) fuel b t) :
    ∃ u, Advances (returnBoundary initial) 12 t u ∧ P256.Proofs.ReadBe.Result b u (returnBoundary initial) input ∧
      SecretAt v (tick+12) 0x101ae5 := by
  have key : (operation .secretKey).2.image ≠ .aesGcm := by decide
  obtain ⟨u, branch, ⟨q, toPop, ipPop, spPop⟩, ⟨z, toRet, _, _, top⟩, toNext, result⟩ :=
    P256.Proofs.ReadBe.finish_exact pre loopState raw
  have count : SecretAt v (tick+1) 0x119172 := base.step key v rc ep call machine valid fp src
    (action := .keep) (by check_register_row) (fun _ h => h)
  have status : SecretAt v (tick+2) 0x119174 := count.step key v rc ep call machine valid fp src
    (action := .keep) (by check_register_row) (fun _ h => h)
  have maskDone : SecretAt v (tick+3) 0x119177 := status.step key v rc ep call machine valid fp src
    (action := .write GuardOp.live) (by check_register_row) (fun _ h => h)
  have afterBranch : SecretAt v (tick+4) 0x119196 := by
    apply maskDone.guardTo key v rc ep call machine valid fp src (op := .branch (.conditional 4) 2 0x1d)
      (GuardOp.register rfl ⟨by decide, by decide⟩ rfl rfl)
    obtain ⟨a, toBranch, dest⟩ := branch
    exact ⟨a,path.trans toBranch,dest⟩
  have released : SecretAt v (tick+5) 0x11919a := afterBranch.step key v rc ep call machine valid fp src
    (action := .write (fun _ => True)) (by check_register_row) (fun _ _ => trivial)
  have located : StackPush.Located table _ _ _ _ _ _ (tick+5) GuardOp.live 0x11919a 272 :=
    ⟨released.paired,fun here => by
      have eq := RunResult.outOfFuel.inj (Option.some.inj (here.rawAdvances.1.symm.trans (path.trans toPop)))
      rw [eq]
      exact ⟨ipPop, by rw [spPop, rsp, BitVec.sub_sub]; rfl⟩⟩
  have p1 := HkdfRows.popLocated key v rc ep call machine valid fp src (depth := 264) located
    (pc := 0x11919a) (len := 1) (dst := 3) (StackRow.register rfl rfl rfl) (by decide)
  have p2 := HkdfRows.popLocated key v rc ep call machine valid fp src (depth := 256) p1
    (pc := 0x11919b) (len := 2) (dst := 12) (StackRow.register rfl rfl rfl) (by decide)
  have p3 := HkdfRows.popLocated key v rc ep call machine valid fp src (depth := 248) p2
    (pc := 0x11919d) (len := 2) (dst := 13) (StackRow.register rfl rfl rfl) (by decide)
  have p4 := HkdfRows.popLocated key v rc ep call machine valid fp src (depth := 240) p3
    (pc := 0x11919f) (len := 2) (dst := 14) (StackRow.register rfl rfl rfl) (by decide)
  have p5 := HkdfRows.popLocated key v rc ep call machine valid fp src (depth := 232) p4
    (pc := 0x1191a1) (len := 2) (dst := 15) (StackRow.register rfl rfl rfl) (by decide)
  have p6 := HkdfRows.popLocated key v rc ep call machine valid fp src (depth := 224) p5
    (pc := 0x1191a3) (len := 1) (dst := 5) (StackRow.register rfl rfl rfl) (by decide)
  have returned := HkdfRows.nestedReturn (depth := 216) (pc := 0x1191a4) key v rc ep call machine valid fp src p6
    (by decide) ⟨_,rfl,rfl⟩ (fun here => by
      have eq := RunResult.outOfFuel.inj (Option.some.inj (here.rawAdvances.1.symm.trans (path.trans toRet)))
      rw [eq,top,retPC]
      decide) (path.trans toNext) (result.rip.trans retPC) (by
        change stackPtr u = stackPtr initial - 216
        have rest : stackPtr u = stackPtr b + 8 := result.rsp
        rw [rest,rsp]
        simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
        rfl)
  exact ⟨u,toNext,result,returned.paired,fun here => (returned.position here).1⟩

end ProvableZdr.Gate.CryptoBridge.P256Body
