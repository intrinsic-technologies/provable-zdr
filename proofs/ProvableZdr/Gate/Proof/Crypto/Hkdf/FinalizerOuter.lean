import Hkdf.Proofs.Standard.Finalize.Suffix.Outer.Prepare
import Hkdf.Proofs.Standard.Finalize.Suffix.Outer.Compression
import ProvableZdr.Gate.Proof.Crypto.Hkdf.FinalizerPad
import ProvableZdr.Gate.Proof.Crypto.Hkdf.Finalizer

namespace ProvableZdr.Gate.Proof.Crypto.HkdfRows.Extract.Finalizer
open Prelude X86 X86.Machine X86.UserProcess X86Proofs CryptoBridge LinuxUser LinuxUserProofs
open Hkdf.Proofs Hkdf.Spec.Program Common.Machine Common.SHA256 Common Spec Spec.Gate
open Standard.Finalize
attribute [local instance] bodyBindings

/-- Pair the entire inner hash, build the outer message, and return from its SHA compression. -/
theorem outerHash {e : Edge} {h ret state initial f g n m c tick args} {key message : ByteArray}
    (v : EntryView e.after initial) (facts : CallFacts .extract args v h ret state)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (entered : AtF v tick 0x2000dd90 528) (path : Advances (returnBoundary initial) tick initial c)
    (pre : CalleePre c (returnBoundary initial) 0x2000dd90 144 176 1264)
    (sp : stackPtr c = stackPtr initial - 528) (si : c.regValue .rsi = stackPtr initial - 192)
    (hmac : HmacAt c (c.regValue .rsi) key message) (size : 64 + message.size < 2^61) :
    ∃ t, Sel v t ∧ Suffix.State c (returnBoundary initial) t ∧ t.RIP = 0x2000e020 ∧
      HashStateAt t (stackPtr c - 232) (NIST.SHA256.compress (Suffix.outerHash key)
        (NIST.Encoding.octetsToBits (tailFirst (HMAC.xorPad (HMAC.keyBlock key) 0x5c ++
          Standards.NIST.SHA2.SHA256.hashBytes (HMAC.xorPad (HMAC.keyBlock key) 0x36 ++ message))))) := by
  obtain ⟨s,picked,stateS,ip,inner,outer,count⟩ := fromHmac v facts src entered path pre sp si hmac size
  obtain ⟨a,⟨j,cov⟩,stateA,ipA,dst,input,blocks,hash,bytes⟩ :=
    Suffix.Outer.Prepare.run_with pre stateS ip inner outer count (Sel v)
      (serialize v facts src pre sp picked stateS ip) (fun pick st ip => pad v facts src pre sp pick st ip)
  apply Suffix.Outer.Compression.run_with pre stateA ipA dst input blocks bytes hash (Sel v)
  intro sha writable one rspSha outSha inSha shaPre
  have push : pushAddr a = stackPtr initial-944 := by
    change stackPtr a - 8 = _
    rw [stateA.rsp,sp]
    bv_omega
  have row : StackPush.Registered HkdfBody.table 0x2000e01b 0x200095c0 (.imm 0x2000e020) :=
    StackPush.register rfl rfl rfl
  obtain ⟨_,wrap⟩ := facts.valid
  have pages : (Stack.region initial Wrapper.extract.stackBudget).Avoids P256.Spec.Program.Routines.InPageTables :=
    fun a ha page => (wrap.stackSeparation.2 _ (Vector.mem_singleton_self _)).2 a ha (.inr page)
  obtain ⟨t,steps,result,returned⟩ := HkdfRows.Compression.stackCall (w := .extract) (by decide) rfl v facts.reached
    facts.endpoint facts.call facts.machine facts.valid facts.footprint src cov.1 one writable (depth := 936) push
    (by rw [rspSha,sp,BitVec.sub_sub]; rfl) (hashOff := 760) (by rw [outSha,sp,BitVec.sub_sub]; rfl)
    (inputOff := 928) (by rw [inSha,sp,BitVec.sub_sub]; rfl) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) pages shaPre row (cov.atPC ipA)
  exact ⟨t,⟨_,cov.1.trans steps,returned.paired⟩,result⟩

end ProvableZdr.Gate.Proof.Crypto.HkdfRows.Extract.Finalizer
