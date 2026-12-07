import Hkdf.Proofs.Standard.Finalize.Suffix.Outer.Output.Serialize
import Hkdf.Proofs.Standard.Finalize.Suffix.Outer.Output.Setup
import ProvableZdr.Gate.Proof.Crypto.Hkdf.FinalizerOuter

set_option maxRecDepth 8192
namespace ProvableZdr.Gate.Proof.Crypto.HkdfRows.Extract.Finalizer
open Prelude X86 X86.Machine X86.UserProcess X86Proofs CryptoBridge LinuxUser LinuxUserProofs
open Hkdf.Proofs Hkdf.Spec.Program Common.Machine Common.SHA256 Common Spec Spec.Gate
open Standard.Finalize Standard.Finalize.Suffix.Outer.Output
attribute [local instance] bodyBindings

private theorem registered : _root_.Crypto.BlockRow.Checked HkdfBody.table.guardedRamWrites? Serialize.rows := by
  check_block_rows Serialize.rows

private theorem classified (pc) (member : pc ∈ Serialize.rows.map _root_.Crypto.BlockRow.pc) :
    StackBlockRow HkdfBody.table 208 pc := by
  change pc ∈ [0x2000e020,0x2000e027,0x2000e02e,0x2000e030,0x2000e032,0x2000e039,0x2000e03b,0x2000e042,0x2000e044,0x2000e04b,0x2000e04d,0x2000e055,0x2000e058,0x2000e060,0x2000e063,0x2000e06b,0x2000e06e,0x2000e075,0x2000e07c,0x2000e083,0x2000e08a,0x2000e091,0x2000e099,0x2000e0a1] at member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact .load ⟨0x2000e020,7,.sib 4 none 0 (.d32 176),32,0⟩
      (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) rfl 176 (by decide) (fun _ => rfl)
  · exact .load ⟨0x2000e027,7,.sib 4 none 0 (.d32 180),32,1⟩
      (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) rfl 180 (by decide) (fun _ => rfl)
  · exact .registers (next := 0x2000e030) (action := .keep) (by check_register_row) (fun _ h => h)
  · exact .registers (next := 0x2000e032) (action := .keep) (by check_register_row) (fun _ h => h)
  · exact .load ⟨0x2000e032,7,.sib 4 none 0 (.d32 184),32,2⟩
      (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) rfl 184 (by decide) (fun _ => rfl)
  · exact .registers (next := 0x2000e03b) (action := .keep) (by check_register_row) (fun _ h => h)
  · exact .load ⟨0x2000e03b,7,.sib 4 none 0 (.d32 188),32,6⟩
      (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) rfl 188 (by decide) (fun _ => rfl)
  · exact .registers (next := 0x2000e044) (action := .keep) (by check_register_row) (fun _ h => h)
  · exact .load ⟨0x2000e044,7,.sib 4 none 0 (.d32 192),32,7⟩
      (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) rfl 192 (by decide) (fun _ => rfl)
  · exact .registers (next := 0x2000e04d) (action := .keep) (by check_register_row) (fun _ h => h)
  · exact .load ⟨0x2000e04d,8,.sib 4 none 0 (.d32 196),32,8⟩
      (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) rfl 196 (by decide) (fun _ => rfl)
  · exact .registers (next := 0x2000e058) (action := .keep) (by check_register_row) (fun _ h => h)
  · exact .load ⟨0x2000e058,8,.sib 4 none 0 (.d32 200),32,9⟩
      (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) rfl 200 (by decide) (fun _ => rfl)
  · exact .registers (next := 0x2000e063) (action := .keep) (by check_register_row) (fun _ h => h)
  · exact .load ⟨0x2000e063,8,.sib 4 none 0 (.d32 204),32,10⟩
      (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) rfl 204 (by decide) (fun _ => rfl)
  · exact .registers (next := 0x2000e06e) (action := .keep) (by check_register_row) (fun _ h => h)
  · obtain ⟨x,val,reg,ip,op⟩ := registeredMove (pc := 0x2000e06e) (by decide)
    exact .move x val reg ip op
  · obtain ⟨x,val,reg,ip,op⟩ := registeredMove (pc := 0x2000e075) (by decide)
    exact .move x val reg ip op
  · obtain ⟨x,val,reg,ip,op⟩ := registeredMove (pc := 0x2000e07c) (by decide)
    exact .move x val reg ip op
  · obtain ⟨x,val,reg,ip,op⟩ := registeredMove (pc := 0x2000e083) (by decide)
    exact .move x val reg ip op
  · obtain ⟨x,val,reg,ip,op⟩ := registeredMove (pc := 0x2000e08a) (by decide)
    exact .move x val reg ip op
  · obtain ⟨x,val,reg,ip,op⟩ := registeredMove (pc := 0x2000e091) (by decide)
    exact .move x val reg ip op
  · obtain ⟨x,val,reg,ip,op⟩ := registeredMove (pc := 0x2000e099) (by decide)
    exact .move x val reg ip op
  · obtain ⟨x,val,reg,ip,op⟩ := registeredMove (pc := 0x2000e0a1) (by decide)
    exact .move x val reg ip op

private theorem stable (pc) (member : pc ∈ Serialize.rows.map _root_.Crypto.BlockRow.pc) :
    ∃ row, HkdfBody.table.lookup pc.toNat = some row ∧ ∀ k, .reg 4 ∉ (row.effect k).components := by
  change pc ∈ [0x2000e020,0x2000e027,0x2000e02e,0x2000e030,0x2000e032,0x2000e039,0x2000e03b,0x2000e042,0x2000e044,0x2000e04b,0x2000e04d,0x2000e055,0x2000e058,0x2000e060,0x2000e063,0x2000e06b,0x2000e06e,0x2000e075,0x2000e07c,0x2000e083,0x2000e08a,0x2000e091,0x2000e099,0x2000e0a1] at member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals exact ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩

/-- The digest stored on the paired wrapper stack is the RFC HMAC output. -/
theorem digest {e : Edge} {h ret state initial f g n m c tick args} {key message : ByteArray}
    (v : EntryView e.after initial) (facts : CallFacts .extract args v h ret state)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (entered : AtF v tick 0x2000dd90 528) (path : Advances (returnBoundary initial) tick initial c)
    (pre : CalleePre c (returnBoundary initial) 0x2000dd90 144 176 1264)
    (sp : stackPtr c = stackPtr initial - 528) (si : c.regValue .rsi = stackPtr initial - 192)
    (hmac : HmacAt c (c.regValue .rsi) key message) (size : 64 + message.size < 2^61) :
    ∃ t, Sel v t ∧ Suffix.State c (returnBoundary initial) t ∧ t.RIP = 0x2000e0a9 ∧
      (MemoryRegion.mk (stackPtr c - 192).toNat 32).HasBytes t.external
        (Standards.RFC.HMAC.hmac Standards.NIST.SHA2.SHA256.hashBytes 64 key message) := by
  obtain ⟨s,⟨j,cov⟩,st,rip,words⟩ := outerHash v facts src entered path pre sp si hmac size
  obtain ⟨t,steps,trace,stT,ripT,bytes⟩ := Serialize.run_observed pre st rip words _ registered.restrict
  have depth : stackPtr s = stackPtr initial-936 := by rw [st.rsp,sp,BitVec.sub_sub]; rfl
  have addr : rspOf s+216 = stackPtr initial-BitVec.ofNat 64 720 := by
    change stackPtr s+216 = _
    rw [depth]
    bv_omega
  have paired := stackBlockPrefix (w := .extract) (by decide) v facts.reached facts.endpoint facts.call facts.machine
    facts.valid facts.footprint src Serialize.rows classified stable cov.1 (trace.mono (by
      intro a hit
      rw [addr] at hit
      exact stackBytesInsideEntry (im := .hkdf) .extract v (stackOfValid .extract facts.valid) (offset := 720)
        (bytes := 32) (by decide) (by decide) hit)) (depth := 936) depth (by decide) (by decide) cov.2
  rw [Suffix.outerHash,Common.serializeHash_hmac_sha256_outer] at bytes
  exact ⟨t,⟨_,cov.1.trans steps,paired⟩,stT,ripT,bytes⟩

end ProvableZdr.Gate.Proof.Crypto.HkdfRows.Extract.Finalizer
