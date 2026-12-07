import Hkdf.Proofs.Standard.Finalize.Suffix.Outer.Output.Normalize
import ProvableZdr.Gate.Proof.Crypto.Hkdf.FinalizerDigest
import ProvableZdr.Gate.Proof.Crypto.Hkdf.FinalizerKey

namespace ProvableZdr.Gate.Proof.Crypto.HkdfRows.Extract.Finalizer
open Prelude X86 X86.Machine X86.UserProcess X86Proofs CryptoBridge LinuxUser LinuxUserProofs
open Hkdf.Proofs Hkdf.Spec.Program Common.Machine Common.SHA256 Common Spec Spec.Gate
open Standard.Finalize
attribute [local instance] bodyBindings

private theorem normalizeSetup : RegisterEffect.Sequence HkdfBody.table 3 0x2000e0a9 GuardOp.live 0x2000e0bb GuardOp.live := by
  apply RegisterEffect.Sequence.cons (target := 0x2000e0ae) (action := .keep) (after := GuardOp.live)
    (by check_register_row) (fun _ h => h)
  apply RegisterEffect.Sequence.cons (target := 0x2000e0b6) (action := .keep) (after := GuardOp.live)
    (by check_register_row) (fun _ h => h)
  exact .cons (action := .keep) (by check_register_row) (fun _ h => h) .stop

/-- The paired run reaches rekeying with the digest and its normalized key block. -/
theorem normalize {e : Edge} {h ret state initial f g n m c tick args} {key message : ByteArray}
    (v : EntryView e.after initial) (facts : CallFacts .extract args v h ret state)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (entered : AtF v tick 0x2000dd90 528) (path : Advances (returnBoundary initial) tick initial c)
    (pre : CalleePre c (returnBoundary initial) 0x2000dd90 144 176 1264)
    (sp : stackPtr c = stackPtr initial - 528) (si : c.regValue .rsi = stackPtr initial - 192)
    (hmac : HmacAt c (c.regValue .rsi) key message) (size : 64 + message.size < 2^61) :
    let d := Standards.RFC.HMAC.hmac Standards.NIST.SHA2.SHA256.hashBytes 64 key message
    ∃ t, Sel v t ∧ Suffix.State c (returnBoundary initial) t ∧ t.RIP = 0x2000e0c0 ∧
      (MemoryRegion.mk (stackPtr c - 192).toNat 32).HasBytes t.external d ∧
      (MemoryRegion.mk (stackPtr c - 336).toNat 64).HasBytes t.external (HMAC.keyBlock d) := by
  obtain ⟨s,⟨j,cov⟩,st,rip,bytes⟩ := digest v facts src entered path pre sp si hmac size
  apply Suffix.Outer.Output.Normalize.run_with pre st rip bytes (Sel v)
  intro r helper setup ip rsp one rspH dest input back ctx
  have argsAt := normalizeSetup.run (w := .extract) (by decide) v facts.reached facts.endpoint facts.call
    facts.machine facts.valid facts.footprint src (cov.atPC rip)
  have reached := cov.1.trans setup
  have located := locateAt (v := v) (tick := j+3) ⟨reached,argsAt.paired⟩ ip (depth := 936)
    (by rw [rsp,sp,BitVec.sub_sub]; rfl)
  have row : StackPush.Registered HkdfBody.table 0x2000e0bb 0x20016320 (.imm 0x2000e0c0) :=
    StackPush.register rfl rfl rfl
  obtain ⟨_,wrap⟩ := facts.valid
  have pages : (Stack.region initial Wrapper.extract.stackBudget).Avoids P256.Spec.Program.Routines.InPageTables :=
    fun a ha page => (wrap.stackSeparation.2 _ (Vector.mem_singleton_self _)).2 a ha (.inr page)
  have called := located.push (w := .extract) (by decide) v facts.reached facts.endpoint facts.call facts.machine
    facts.valid facts.footprint src row pages (by decide) (by decide)
  exact shortKey v facts src ctx bytes.1 called (reached.trans one) (by rw [rspH,sp,BitVec.sub_sub]; rfl)
    (by rw [dest,sp,BitVec.sub_sub]; rfl) (by rw [input,sp,BitVec.sub_sub]; rfl)
    (by rw [back,sp,BitVec.sub_sub]; rfl)

end ProvableZdr.Gate.Proof.Crypto.HkdfRows.Extract.Finalizer
