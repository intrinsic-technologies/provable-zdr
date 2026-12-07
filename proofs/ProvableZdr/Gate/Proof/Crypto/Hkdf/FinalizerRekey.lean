import Hkdf.Proofs.Standard.Finalize.Suffix.Rekey
import ProvableZdr.Gate.Proof.Crypto.Hkdf.FinalizerNormalize
import ProvableZdr.Gate.Proof.Crypto.Hkdf.FinalizerRekeyRows
import ProvableZdr.Gate.Proof.Crypto.Hkdf.PadPrefix

namespace ProvableZdr.Gate.Proof.Crypto.HkdfRows.Extract.Finalizer
open Prelude X86 X86.Machine X86.UserProcess X86Proofs CryptoBridge LinuxUser LinuxUserProofs
open Hkdf.Proofs Hkdf.Spec.Program Common.Machine Common.SHA256 Common Spec Spec.Gate
open Standard.Finalize Standard.Finalize.Suffix.Rekey
attribute [local instance] bodyBindings

private theorem padEntry (outer : Bool) : RegisterEffect.Sequence HkdfBody.table 2
    (if outer then 0x2000e159 else 0x2000e0c0) GuardOp.live (padVariant outer).entry GuardOp.live := by
  cases outer
  · apply RegisterEffect.Sequence.cons (target := 0x2000e0c5) (after := GuardOp.live) (action := .keep)
      (by check_register_row) (fun _ h => h)
    exact .cons (action := .keep) (by check_register_row) (fun _ h => h) .stop
  · apply RegisterEffect.Sequence.cons (target := 0x2000e15e) (after := GuardOp.live) (action := .keep)
      (by check_register_row) (fun _ h => h)
    exact .cons (action := .keep) (by check_register_row) (fun _ h => h) .stop

private theorem rekeyRunner {e : Edge} {h ret state initial f g n m c args}
    (v : EntryView e.after initial) (facts : CallFacts .extract args v h ret state)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (sp : stackPtr c = stackPtr initial - 528) :
    Runner c (returnBoundary initial) (Sel v)
      (fun o => _root_.Crypto.BlockRow.restrict (Stages.setupRows o) HkdfBody.table.guardedRamWrites?)
      (_root_.Crypto.BlockRow.restrict Stages.copy_runRows HkdfBody.table.guardedRamWrites?) := by
  obtain ⟨_,wrap⟩ := facts.valid
  have inside {a} (hit : (Stack.region c 1264).Contains a) : callFrame .extract e a :=
    .inr (.inl (stackInside v facts.call wrap.stack (depth := 528) (by decide) sp hit))
  have depth {s : RamState} (rsp : stackPtr s = stackPtr c-408) : stackPtr s = stackPtr initial-936 := by
    rw [rsp,sp,BitVec.sub_sub]; rfl
  constructor
  · intro outer
    cases outer
    · exact RekeyRows.Inner.registered.restrict
    · exact RekeyRows.Outer.registered.restrict
  · exact RekeyRows.Copy.registered.restrict
  · rintro outer s u t bytes ⟨j,cov⟩ ip entry cond steps
    have start := (padEntry outer).run (w := .extract) (by decide) v facts.reached facts.endpoint facts.call facts.machine
      facts.valid facts.footprint src (cov.atPC ip)
    have rows : PadRows HkdfBody.table (padVariant outer) := rekeyPadRows (by cases outer <;> simp [padVariant])
    have addr : Common.StreamPadding.base .hmac c+72 = stackPtr initial-BitVec.ofNat 64 864 := by
      change stackPtr c - 408 + 72 = _
      rw [sp]
      bv_omega
    have hashed := padPrefix (w := .extract) (by decide) v facts.reached facts.endpoint facts.call facts.machine
      facts.valid facts.footprint src _ rows (cov.1.trans entry) cond (by
        intro a hit
        rw [addr] at hit
        exact stackBytesInsideEntry (im := .hkdf) .extract v wrap.stack (offset := 864) (bytes := 64) (by decide) (by decide) hit)
      start.paired
    exact ⟨_,(cov.1.trans entry).trans steps,hashed.paired⟩
  · rintro outer s t ⟨j,cov⟩ rsp steps trace
    refine ⟨_,cov.1.trans steps,?_⟩
    cases outer
    · exact stackBlockPrefix (w := .extract) (by decide) v facts.reached facts.endpoint facts.call facts.machine facts.valid
        facts.footprint src _ RekeyRows.Inner.classified RekeyRows.Inner.stable cov.1 (trace.mono (fun _ => inside))
        (depth := 936) (depth rsp) (by decide) (by decide) cov.2
    · exact stackBlockPrefix (w := .extract) (by decide) v facts.reached facts.endpoint facts.call facts.machine facts.valid
        facts.footprint src _ RekeyRows.Outer.classified RekeyRows.Outer.stable cov.1 (trace.mono (fun _ => inside))
        (depth := 936) (depth rsp) (by decide) (by decide) cov.2
  · rintro outer s hash bytes ⟨j,cov⟩ rsp rip sha writable one rspSha outSha inSha shaPre
    let pc : BitVec 64 := if outer then 0x2000e1aa else 0x2000e154
    let hashOff : Nat := if outer then 928 else 688
    have row : StackPush.Registered HkdfBody.table pc 0x200095c0 (.imm (pc+5)) := by
      cases outer <;> exact StackPush.register rfl rfl rfl
    have push : pushAddr s = stackPtr initial-944 := by
      change stackPtr s-8=_
      rw [depth rsp,BitVec.sub_sub]; rfl
    have out : sha.regValue .rdi = stackPtr initial-BitVec.ofNat 64 hashOff := by
      rw [outSha,depth rsp]
      cases outer <;> simp only [hashOff,Suffix.Rekey.Compression.hashOffset,Bool.false_eq_true,ite_false,ite_true] <;> bv_omega
    have pages : (Stack.region initial Wrapper.extract.stackBudget).Avoids P256.Spec.Program.Routines.InPageTables :=
      fun a ha page => (wrap.stackSeparation.2 _ (Vector.mem_singleton_self _)).2 a ha (.inr page)
    obtain ⟨t,steps,result,returned⟩ := HkdfRows.Compression.stackCall (w := .extract) (by decide) rfl v facts.reached
      facts.endpoint facts.call facts.machine facts.valid facts.footprint src cov.1 one writable (depth := 936) push
      (by rw [rspSha,sp,BitVec.sub_sub]; rfl) (hashOff := hashOff) out
      (inputOff := 864) (by rw [inSha,sp,BitVec.sub_sub]; rfl) (by decide) (by decide)
      (by cases outer <;> decide) (by cases outer <;> decide) (by decide) (by decide) pages shaPre row (cov.atPC rip)
    exact ⟨t,⟨_,cov.1.trans steps,returned.paired⟩,result⟩
  · rintro s t ⟨j,cov⟩ rsp steps trace
    refine ⟨_,cov.1.trans steps,?_⟩
    exact stackBlockPrefix (w := .extract) (by decide) v facts.reached facts.endpoint facts.call facts.machine facts.valid
      facts.footprint src _ RekeyRows.Copy.classified RekeyRows.Copy.stable cov.1 (trace.mono (fun _ => inside))
      (depth := 936) (depth rsp) (by decide) (by decide) cov.2

/-- The rekey pads, both SHA calls, and the two packed chaining states on the paired run. -/
theorem rekey {e : Edge} {h ret state initial f g n m c tick args} {key message : ByteArray}
    (v : EntryView e.after initial) (facts : CallFacts .extract args v h ret state)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (entered : AtF v tick 0x2000dd90 528) (path : Advances (returnBoundary initial) tick initial c)
    (pre : CalleePre c (returnBoundary initial) 0x2000dd90 144 176 1264)
    (sp : stackPtr c = stackPtr initial - 528) (si : c.regValue .rsi = stackPtr initial - 192)
    (hmac : HmacAt c (c.regValue .rsi) key message) (size : 64 + message.size < 2^61) :
    let d := Standards.RFC.HMAC.hmac Standards.NIST.SHA2.SHA256.hashBytes 64 key message
    ∃ t, Sel v t ∧ Suffix.State c (returnBoundary initial) t ∧ t.RIP = 0x2000e240 ∧
      (MemoryRegion.mk (stackPtr c - 192).toNat 32).HasBytes t.external d ∧
      Suffix.RekeyedAt t (stackPtr c - 120) d := by
  obtain ⟨s,picked,st,ip,bytes,keyBlock⟩ := normalize v facts src entered path pre sp si hmac size
  exact Suffix.Rekey.run_with pre st ip bytes keyBlock (Sel v) picked (rekeyRunner v facts src sp)

end ProvableZdr.Gate.Proof.Crypto.HkdfRows.Extract.Finalizer
