import Hkdf.Proofs.NewExpand.Expand.Positive.Iteration.Finalize.Block
import ProvableZdr.Gate.CryptoBridge.Walk.StackPreservation
import ProvableZdr.Gate.Proof.Crypto.Hkdf.StackBlock
import ProvableZdr.Gate.Proof.Crypto.Hkdf.Move
import ProvableZdr.Gate.Proof.Crypto.Hkdf.ExpandStackCalls

namespace ProvableZdr.Gate.Proof.Crypto.HkdfRows.Expand
open Prelude X86 X86.Machine X86.UserProcess X86Proofs CryptoBridge LinuxUser LinuxUserProofs
open Hkdf.Proofs Hkdf.Spec.Program Common.CallFrame Common.Machine Common.SHA256 NewExpand NewExpand.Expand Finalize Spec Spec.Gate
attribute [local instance] bodyBindings

private abbrev start (site : CompressionSite) := Extracted.textAddress + BitVec.ofNat 64 site.copyOffset

private theorem registeredCopy (site : CompressionSite) : _root_.Crypto.BlockRow.Checked HkdfBody.table.guardedRamWrites?
    (Copy.rows (start site)) := by
  cases site <;> check_block_rows Copy.rows

private theorem copyRows (site : CompressionSite) (pc) (member : pc ∈ (Copy.rows (start site)).map _root_.Crypto.BlockRow.pc) :
    StackBlockRow HkdfBody.table 136 pc := by
  change pc ∈ [start site, start site+8, start site+13, start site+18, start site+23, start site+28, start site+33, start site+38, start site+43, start site+48, start site+53, start site+58, start site+63, start site+68] at member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine .load ⟨start site,8,.sib 4 none 0 (.d32 128),64,0⟩ ?_ rfl 128 (by cases site <;> decide) (fun _ => rfl)
    cases site <;> exact ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl
  · obtain ⟨x,val,row,ip,op⟩ := registeredMove (pc := start site+8) (by cases site <;> decide)
    exact .move x val row ip op
  · refine .load ⟨start site+13,5,.sib 4 none 0 (.d8 120),64,0⟩ ?_ rfl 120 (by cases site <;> decide) (fun _ => rfl)
    cases site <;> exact ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl
  · obtain ⟨x,val,row,ip,op⟩ := registeredMove (pc := start site+18) (by cases site <;> decide)
    exact .move x val row ip op
  · refine .load ⟨start site+23,5,.sib 4 none 0 (.d8 112),64,0⟩ ?_ rfl 112 (by cases site <;> decide) (fun _ => rfl)
    cases site <;> exact ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl
  · obtain ⟨x,val,row,ip,op⟩ := registeredMove (pc := start site+28) (by cases site <;> decide)
    exact .move x val row ip op
  · refine .load ⟨start site+33,5,.sib 4 none 0 (.d8 104),64,0⟩ ?_ rfl 104 (by cases site <;> decide) (fun _ => rfl)
    cases site <;> exact ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl
  · obtain ⟨x,val,row,ip,op⟩ := registeredMove (pc := start site+38) (by cases site <;> decide)
    exact .move x val row ip op
  · refine .load ⟨start site+43,5,.sib 4 none 0 (.d8 96),64,0⟩ ?_ rfl 96 (by cases site <;> decide) (fun _ => rfl)
    cases site <;> exact ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl
  · obtain ⟨x,val,row,ip,op⟩ := registeredMove (pc := start site+48) (by cases site <;> decide)
    exact .move x val row ip op
  · refine .load ⟨start site+53,5,.sib 4 none 0 (.d8 80),64,0⟩ ?_ rfl 80 (by cases site <;> decide) (fun _ => rfl)
    cases site <;> exact ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl
  · refine .load ⟨start site+58,5,.sib 4 none 0 (.d8 88),64,1⟩ ?_ rfl 88 (by cases site <;> decide) (fun _ => rfl)
    cases site <;> exact ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl
  · obtain ⟨x,val,row,ip,op⟩ := registeredMove (pc := start site+63) (by cases site <;> decide)
    exact .move x val row ip op
  · obtain ⟨x,val,row,ip,op⟩ := registeredMove (pc := start site+68) (by cases site <;> decide)
    exact .move x val row ip op

private theorem copyStable (site : CompressionSite) (pc) (member : pc ∈ (Copy.rows (start site)).map _root_.Crypto.BlockRow.pc) :
    RegisterEffect.PreservesStack HkdfBody.table pc := by
  change pc ∈ [start site, start site+8, start site+13, start site+18, start site+23, start site+28, start site+33, start site+38, start site+43, start site+48, start site+53, start site+58, start site+63, start site+68] at member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals cases site <;> exact ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩

private theorem setupRows (site : CompressionSite) :
    RegisterEffect.Sequence HkdfBody.table site.setupSteps (Extracted.textAddress+BitVec.ofNat 64 site.setupOffset)
      GuardOp.live site.pc GuardOp.live := by
  cases site with
  | extra =>
    apply RegisterEffect.Sequence.cons (action := .keep) (target := 0x2000f9f0) (after := GuardOp.live)
      (by check_register_row) (fun _ h => h)
    apply RegisterEffect.Sequence.cons (action := .keep) (target := 0x2000f9f8) (after := GuardOp.live)
      (by check_register_row) (fun _ h => h)
    exact .cons (action := .keep) (by check_register_row) (fun _ h => h) .stop
  | inner =>
    apply RegisterEffect.Sequence.cons (action := .keep) (target := 0x2000f3a5) (after := GuardOp.live)
      (by check_register_row) (fun _ h => h)
    apply RegisterEffect.Sequence.cons (action := .keep) (target := 0x2000f3ad) (after := GuardOp.live)
      (by check_register_row) (fun _ h => h)
    apply RegisterEffect.Sequence.cons (action := .keep) (target := 0x2000f3b0) (after := GuardOp.live)
      (by check_register_row) (fun _ h => h)
    apply RegisterEffect.Sequence.cons (action := .keep) (target := 0x2000f3b5) (after := GuardOp.live)
      (by check_register_row) (fun _ h => h)
    exact .cons (action := .keep) (by check_register_row) (fun _ h => h) .stop
  | outer =>
    apply RegisterEffect.Sequence.cons (action := .keep) (target := 0x2000f4bb) (after := GuardOp.live)
      (by check_register_row) (fun _ h => h)
    apply RegisterEffect.Sequence.cons (action := .keep) (target := 0x2000f4c3) (after := GuardOp.live)
      (by check_register_row) (fun _ h => h)
    exact .cons (action := .keep) (by check_register_row) (fun _ h => h) .stop

private theorem hashRow (site : CompressionSite) :
    StackPush.Registered HkdfBody.table site.pc 0x200095c0 (.imm (site.pc+5)) := by
  cases site <;> exact StackPush.register rfl rfl rfl

/-- Each final-block path copies seven stack words, sets the SHA arguments, and pairs the
compression through the return to the padding code. -/
theorem finalBlock {e : Edge} {h ret state initial args tick entry s key block length hash n}
    (v : EntryView e.after initial) (facts : CallFacts .expand args v h ret state) (atS : Covered v tick s)
    (caller : stackPtr entry = stackPtr initial-384) {regions : Vector MemoryRegion n}
    (pre : BodyPre entry (returnBoundary initial) key length) (frame : Running entry (returnBoundary initial) regions s)
    (inStack : Stack.region entry 2264 ∈ regions) (avoid : ∀ r ∈ regions, r.Avoids InProgram)
    (sp : stackPtr s = stackPtr entry-536) (site : CompressionSite) (pc : s.RIP = start site)
    (src : site = .outer → s.regValue .r13 = stackPtr s+16)
    (bytes : (⟨(stackPtr s+80).toNat,64⟩ : MemoryRegion).HasBytes s.external block)
    (eighth : slot s 72 = slot s 136) (words : HashStateAt s (stackPtr s+BitVec.ofNat 64 site.hashOffset) hash) :
    ∃ t, Running s (returnBoundary initial) (site.blockWrites (stackPtr s)) t ∧ t.RIP = site.pc+(5 : BitVec 64) ∧
      stackPtr t = stackPtr s ∧
      (∀ r ∈ ([.rbx,.rbp,.r12,.r13,.r14,.r15] : List Syntax.Reg), t.regValue r = site.savedReg s r) ∧
      t.MXCSR = s.MXCSR ∧ t.FP87_Control = s.FP87_Control ∧
      HashStateAt t (stackPtr s+BitVec.ofNat 64 site.hashOffset)
        (Hkdf.Proofs.NIST.SHA256.compress hash (Hkdf.Proofs.NIST.Encoding.octetsToBits block)) ∧
      ∃ j, Covered v j t := by
  obtain ⟨_,wrap⟩ := facts.valid
  obtain ⟨_,_,execution⟩ := labeledExpand.1 initial args facts.machine facts.valid
  obtain ⟨_,_,cursor⟩ := keyCursorAtCall .expand args (by decide) v facts.reached facts.endpoint facts.call facts.machine
    facts.valid facts.footprint execution
  have stack : stackPtr s = stackPtr initial-920 := by rw [sp,caller,BitVec.sub_sub]; rfl
  apply compressBlockWith (fun t => ∃ j, Covered v j t) pre frame inStack avoid sp site pc src bytes eighth words _
    (registeredCopy site).restrict
  · intro u run trace
    refine ⟨tick+14,atS.1.trans run,?_⟩
    apply stackBlockPrefix (w := .expand) (by decide) v facts.reached facts.endpoint facts.call facts.machine facts.valid
      facts.footprint cursor _ (copyRows site) (copyStable site) atS.1 _ (depth := 920) stack (by decide) (by decide) atS.2
    apply trace.mono
    intro a hit
    have addr : stackPtr s+16 = stackPtr initial-904 := by rw [stack]; bv_omega
    exact stackBytesInsideEntry (im := .hkdf) .expand v wrap.stack (offset := 904) (bytes := 56) (by decide) (by decide) (addr ▸ hit)
  · rintro u t ⟨j,atU⟩ ip setup spT ipT dst read
    have atT : Covered v (j+site.setupSteps) t := ⟨atU.1.trans setup,((setupRows site).run (w := .expand)
      (by decide) v facts.reached facts.endpoint facts.call facts.machine facts.valid facts.footprint cursor (atU.atPC ip)).paired⟩
    apply hashStack v facts atT ipT (spT.trans stack) (hashRow site)
      (readOff := 904) (writeOff := 920-site.hashOffset)
    · rw [read,stack]; bv_omega
    · rw [dst,stack]; cases site <;> simp only [CompressionSite.hashOffset, Nat.reduceSub] <;> bv_omega
    · decide
    · decide
    · cases site <;> decide
    · cases site <;> decide

end ProvableZdr.Gate.Proof.Crypto.HkdfRows.Expand
