import Hkdf.Proofs.Standard.Finalize.Suffix.Return
import ProvableZdr.Gate.Proof.Crypto.Hkdf.FinalizerRekey
import ProvableZdr.Gate.CryptoBridge.Walk.CopyRepeat

set_option maxRecDepth 8192
namespace ProvableZdr.Gate.Proof.Crypto.HkdfRows.Extract.Finalizer
open Prelude X86 X86.Machine X86.UserProcess X86Proofs CryptoBridge LinuxUser LinuxUserProofs
open Hkdf.Proofs Hkdf.Spec.Program Common.Machine Common Spec Spec.Gate
open Standard.Finalize Standard.Finalize.Suffix.Return
open CryptoBridge.P256Body (CopySite)
attribute [local instance] bodyBindings

private theorem registered : _root_.Crypto.BlockRow.Checked HkdfBody.table.guardedRamWrites? Stores.rows := by
  check_block_rows Stores.rows

private theorem classified (pc) (member : pc ∈ Stores.rows.map _root_.Crypto.BlockRow.pc) :
    StackBlockRow HkdfBody.table 248 pc := by
  change pc ∈ [0x2000e240,0x2000e248,0x2000e24c,0x2000e254,0x2000e258,0x2000e260,0x2000e268,0x2000e26c,0x2000e26f] at member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact .load ⟨0x2000e240,8,.sib 4 none 0 (.d32 240),64,0⟩
      (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) rfl 240 (by decide) (fun _ => rfl)
  · obtain ⟨x,val,reg,ip,op⟩ := registeredMove (pc := 0x2000e248) (by decide)
    exact .move x val reg ip op
  · exact .load ⟨0x2000e24c,8,.sib 4 none 0 (.d32 232),64,0⟩
      (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) rfl 232 (by decide) (fun _ => rfl)
  · obtain ⟨x,val,reg,ip,op⟩ := registeredMove (pc := 0x2000e254) (by decide)
    exact .move x val reg ip op
  · exact .load ⟨0x2000e258,8,.sib 4 none 0 (.d32 216),64,0⟩
      (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) rfl 216 (by decide) (fun _ => rfl)
  · exact .load ⟨0x2000e260,8,.sib 4 none 0 (.d32 224),64,1⟩
      (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) rfl 224 (by decide) (fun _ => rfl)
  · obtain ⟨x,val,reg,ip,op⟩ := registeredMove (pc := 0x2000e268) (by decide)
    exact .move x val reg ip op
  · obtain ⟨x,val,reg,ip,op⟩ := registeredMove (pc := 0x2000e26c) (by decide)
    exact .move x val reg ip op
  · obtain ⟨x,val,reg,ip,op⟩ := registeredMove (pc := 0x2000e26f) (by decide)
    exact .move x val reg ip op

private theorem stable (pc) (member : pc ∈ Stores.rows.map _root_.Crypto.BlockRow.pc) :
    ∃ row, HkdfBody.table.lookup pc.toNat = some row ∧ ∀ k, .reg 4 ∉ (row.effect k).components := by
  change pc ∈ [0x2000e240,0x2000e248,0x2000e24c,0x2000e254,0x2000e258,0x2000e260,0x2000e268,0x2000e26c,0x2000e26f] at member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals exact ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩

private theorem returnLoop {u : RamState} (ready : ReadyToStep u) (loaded : ProgramLoaded u)
    (pre : Common.Instructions.RepMovsq.RepMovsqPre 0x2000e287 u) (count : (rcx.read u).toNat = 10) :
    CopySite.words.loop u 10 := by
  have code := programText_slice (programLoaded_codeIn loaded) 0xe287 [0xf3,0x48,0xa5] (by decide) (by decide +kernel)
  have rc : rcx.read u = BitVec.ofNat 64 10 := BitVec.eq_of_toNat_eq count
  refine ⟨ready.midRep,pre.df,pre.rip ▸ code.bytesAt,pre.rip ▸ code.low (by decide) (by decide),rc,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals first
    | simpa only [count,pre.rip] using pre.srcLow
    | simpa only [count,pre.rip] using pre.dstLow
    | simpa only [count,pre.rip] using pre.srcMem
    | simpa only [count,pre.rip] using pre.dstMem
    | simpa only [count,pre.rip] using pre.disjoint
    | simpa only [count,pre.rip] using pre.dstTables
    | simpa only [count,pre.rip] using pre.dstCode

private theorem copySetupRows : RegisterEffect.Sequence HkdfBody.table 4 0x2000e273 GuardOp.live 0x2000e287 GuardOp.live := by
  apply RegisterEffect.Sequence.cons (target := 0x2000e276) (action := .keep) (after := GuardOp.live)
    (by check_register_row) (fun _ h => h)
  apply RegisterEffect.Sequence.cons (target := 0x2000e27a) (action := .write (fun _ => True)) (after := GuardOp.live)
    (by check_register_row) (fun _ _ => trivial)
  apply RegisterEffect.Sequence.cons (target := 0x2000e282) (action := .keep) (after := GuardOp.live)
    (by check_register_row) (fun _ h => h)
  exact .cons (action := .keep) (by check_register_row) (fun _ h => h) .stop

private theorem releaseRows : RegisterEffect.Sequence HkdfBody.table 2 0x2000e28a GuardOp.live 0x2000e294 GuardOp.live := by
  apply RegisterEffect.Sequence.cons (target := 0x2000e28d) (action := .keep) (after := GuardOp.live)
    (by check_register_row) (fun _ h => h)
  exact .cons (action := .write (fun _ => True)) (by check_register_row) (fun _ _ => trivial) .stop

private theorem written {s : RamState} {a} (hit : _root_.Crypto.WritesByte (Stores.effect s).writes a) :
    (Component.mem (s.regValue .rbx) 176).Covers a := by
  have slot {off len : Nat} (fits : off+len ≤ 176)
      (hit : (Component.mem (s.regValue .rbx + BitVec.ofNat 64 off) len).Covers a) :
      (Component.mem (s.regValue .rbx) 176).Covers a := by
    obtain ⟨i,hi,rfl⟩ := hit
    exact ⟨off+i,by omega,by rw [BitVec.ofNat_add,BitVec.add_assoc]⟩
  obtain ⟨w,mem,hit⟩ := hit
  simp only [Stores.effect,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp only [Write.component,Operand.component,Operand.read_reg64] at hit
  · exact hit.elim
  · exact hit.elim
  · exact slot (off := 24) (len := 8) (by decide) hit
  · exact slot (off := 16) (len := 8) (by decide) hit
  · exact slot (off := 8) (len := 8) (by decide) hit
  · apply slot (off := 0) (len := 8) (by decide)
    rw [show s.regValue .rbx + BitVec.ofNat 64 0 = s.regValue .rbx from BitVec.add_zero _]
    exact hit
  · exact slot (off := 95) (len := 1) (by decide) hit

/-- Pair the complete HMAC finalizer from callee entry to its actual return state. -/
theorem rows : Extract.FinalizerRows := by
  intro args h e ret state initial v facts tick c key message entered path pre sp input output hmac size
  obtain ⟨_,_,exec⟩ := labeledExtract.1 initial args facts.machine facts.valid
  obtain ⟨_,_,src⟩ := keyCursorAtCall .extract args (by decide) v facts.reached facts.endpoint facts.call facts.machine
    facts.valid facts.footprint exec
  obtain ⟨s,⟨j,cov⟩,st,ip,bytes,packed⟩ := rekey v facts src entered path pre sp input hmac size
  obtain ⟨t,⟨n,endCov⟩,res,digest,_⟩ := Suffix.Return.run_with pre st ip bytes packed (Sel v) _ registered.restrict
    (by
      intro u steps trace
      have paired := stackBlockPrefix (w := .extract) (by decide) v facts.reached facts.endpoint facts.call facts.machine
        facts.valid facts.footprint src Stores.rows classified stable cov.1 (trace.mono (by
          intro a hit
          have byte := written hit
          rw [st.rbx,output] at byte
          exact stackBytesInsideEntry (im := .hkdf) .extract v (stackOfValid .extract facts.valid) (offset := 400) (bytes := 176)
            (by decide) (by decide) byte)) (depth := 936) (by rw [st.rsp,sp,BitVec.sub_sub]; rfl)
        (by decide) (by decide) cov.2
      exact ⟨_,cov.1.trans steps,paired⟩) (by
      rintro u a t ⟨k,covU⟩ ipU setup ready loaded rep count inA outA iterations
      have argsAt := copySetupRows.run (w := .extract) (by decide) v facts.reached facts.endpoint facts.call
        facts.machine facts.valid facts.footprint src (covU.atPC ipU)
      have atA := covU.1.trans setup
      have repeated := CopyRepeat.copyPhasePrefix (w := .extract) (by decide) v facts.reached facts.endpoint facts.call
        facts.machine facts.valid facts.footprint src .words (releasePC := 0x2000e287) ⟨_,rfl,rfl,rfl,rfl⟩
        argsAt atA rep.rip (count := 10) (BitVec.eq_of_toNat_eq count) (fun _ => returnLoop ready loaded rep count)
        (boundary_ne_program pre.outerBoundary (inProgram_of_textOffset 0xe287 (by decide)))
        (boundary_ne_program pre.outerBoundary (inProgram_of_textOffset 0xe28a (by decide))) (by
          intro i hi
          rw [inA,sp,BitVec.sub_sub]
          exact stackWatched v facts src (off := 648) (bytes := 80) (by decide) (by decide) hi) (by
          intro i hi
          rw [outA,output,show stackPtr initial-400+96 = stackPtr initial-304 by bv_omega]
          exact stackBytesInsideEntry (im := .hkdf) .extract v (stackOfValid .extract facts.valid) (offset := 304) (bytes := 80)
            (by decide) (by decide) ⟨i,hi,rfl⟩)
      exact ⟨_,atA.trans iterations,repeated.paired⟩) (by
      rintro x u r t ⟨k,covX⟩ pc run rsp pops low one result
      have released := releaseRows.run (w := .extract) (by decide) v facts.reached facts.endpoint facts.call facts.machine
        facts.valid facts.footprint src (covX.atPC pc)
      have atU := covX.1.trans run
      have located : AtF v (k+2) 0x2000e294 568 := by
        refine ⟨released.paired,?_⟩
        intro q p ker here
        have ip := released.rip here
        cases Option.some.inj (here.rawAdvances.1.symm.trans atU)
        exact ⟨ip,by rw [rsp,sp,BitVec.sub_sub]; rfl⟩
      have rbx := popLocated (w := .extract) (by decide) v facts.reached facts.endpoint facts.call facts.machine
        facts.valid facts.footprint src (depth := 560) located
        (show StackPop.Registered HkdfBody.table 0x2000e294 1 3 from StackRow.register rfl rfl rfl) (by decide)
      have r12 := popLocated (w := .extract) (by decide) v facts.reached facts.endpoint facts.call facts.machine
        facts.valid facts.footprint src (depth := 552) rbx
        (show StackPop.Registered HkdfBody.table 0x2000e295 2 12 from StackRow.register rfl rfl rfl) (by decide)
      have r13 := popLocated (w := .extract) (by decide) v facts.reached facts.endpoint facts.call facts.machine
        facts.valid facts.footprint src (depth := 544) r12
        (show StackPop.Registered HkdfBody.table 0x2000e297 2 13 from StackRow.register rfl rfl rfl) (by decide)
      have r14 := popLocated (w := .extract) (by decide) v facts.reached facts.endpoint facts.call facts.machine
        facts.valid facts.footprint src (depth := 536) r13
        (show StackPop.Registered HkdfBody.table 0x2000e299 2 14 from StackRow.register rfl rfl rfl) (by decide)
      have r15 := popLocated (w := .extract) (by decide) v facts.reached facts.endpoint facts.call facts.machine
        facts.valid facts.footprint src (depth := 528) r14
        (show StackPop.Registered HkdfBody.table 0x2000e29b 2 15 from StackRow.register rfl rfl rfl) (by decide)
      have atRet := atU.trans pops
      have finalSP : stackPtr t = stackPtr initial - 520 := by
        apply result.rsp.trans
        change stackPtr c+8=_
        rw [sp]
        bv_omega
      have returned := nestedReturn (w := .extract) (depth := 520) (by decide) v facts.reached facts.endpoint facts.call
        facts.machine facts.valid facts.footprint src r15 (by decide) ⟨_,rfl,rfl⟩ (by
          intro q p ker here
          cases Option.some.inj (here.rawAdvances.1.symm.trans atRet)
          exact low) (atRet.trans one) result.rip finalSP
      exact ⟨_,atRet.trans one,returned.paired⟩)
  exact ⟨n,t,endCov,res,digest⟩

end ProvableZdr.Gate.Proof.Crypto.HkdfRows.Extract.Finalizer
