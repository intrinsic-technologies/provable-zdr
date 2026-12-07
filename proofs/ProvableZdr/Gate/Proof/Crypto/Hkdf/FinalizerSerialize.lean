import Hkdf.Proofs.Standard.Finalize.Suffix.Outer.Prepare.Execution
import ProvableZdr.Gate.Proof.Crypto.Hkdf.FinalizerEntry
import ProvableZdr.Gate.Proof.Crypto.Hkdf.StackBlock

set_option maxRecDepth 8192

namespace ProvableZdr.Gate.Proof.Crypto.HkdfRows.Extract.Finalizer
open Prelude X86 X86.Machine X86.UserProcess X86Proofs CryptoBridge LinuxUser LinuxUserProofs
open Hkdf.Proofs Hkdf.Spec.Program Common.Machine Spec Spec.Gate
open Standard.Finalize Standard.Finalize.Suffix.Outer.Prepare
attribute [local instance] bodyBindings

private theorem registered : _root_.Crypto.BlockRow.Checked HkdfBody.table.guardedRamWrites? Serialize.rows := by
  check_block_rows Serialize.rows

private theorem classified (pc) (member : pc ∈ Serialize.rows.map _root_.Crypto.BlockRow.pc) :
    StackBlockRow HkdfBody.table 168 pc := by
  change pc ∈ [0x2000df0d,0x2000df14,0x2000df1b,0x2000df1d,0x2000df1f,0x2000df26,0x2000df28,0x2000df2f,0x2000df31,0x2000df39,0x2000df3c,0x2000df44,0x2000df47,0x2000df4f,0x2000df52,0x2000df5a,0x2000df5d,0x2000df65,0x2000df69,0x2000df6d,0x2000df71,0x2000df75,0x2000df7a,0x2000df7f,0x2000df84] at member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact .load ⟨0x2000df0d,7,.sib 4 none 0 (.d32 136),32,0⟩
      (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) rfl 136 (by decide) (fun _ => rfl)
  · exact .load ⟨0x2000df14,7,.sib 4 none 0 (.d32 140),32,1⟩
      (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) rfl 140 (by decide) (fun _ => rfl)
  · exact .registers (next := 0x2000df1d) (action := .keep) (by check_register_row) (fun _ h => h)
  · exact .registers (next := 0x2000df1f) (action := .keep) (by check_register_row) (fun _ h => h)
  · exact .load ⟨0x2000df1f,7,.sib 4 none 0 (.d32 144),32,2⟩
      (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) rfl 144 (by decide) (fun _ => rfl)
  · exact .registers (next := 0x2000df28) (action := .keep) (by check_register_row) (fun _ h => h)
  · exact .load ⟨0x2000df28,7,.sib 4 none 0 (.d32 148),32,6⟩
      (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) rfl 148 (by decide) (fun _ => rfl)
  · exact .registers (next := 0x2000df31) (action := .keep) (by check_register_row) (fun _ h => h)
  · exact .load ⟨0x2000df31,8,.sib 4 none 0 (.d32 152),32,8⟩
      (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) rfl 152 (by decide) (fun _ => rfl)
  · exact .registers (next := 0x2000df3c) (action := .keep) (by check_register_row) (fun _ h => h)
  · exact .load ⟨0x2000df3c,8,.sib 4 none 0 (.d32 156),32,9⟩
      (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) rfl 156 (by decide) (fun _ => rfl)
  · exact .registers (next := 0x2000df47) (action := .keep) (by check_register_row) (fun _ h => h)
  · exact .load ⟨0x2000df47,8,.sib 4 none 0 (.d32 160),32,10⟩
      (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) rfl 160 (by decide) (fun _ => rfl)
  · exact .registers (next := 0x2000df52) (action := .keep) (by check_register_row) (fun _ h => h)
  · exact .load ⟨0x2000df52,8,.sib 4 none 0 (.d32 164),32,11⟩
      (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) rfl 164 (by decide) (fun _ => rfl)
  · exact .registers (next := 0x2000df5d) (action := .keep) (by check_register_row) (fun _ h => h)
  · exact .registers (next := 0x2000df65) (action := .keep) (by check_register_row) (fun _ h => h)
  · obtain ⟨x,val,reg,ip,op⟩ := registeredMove (pc := 0x2000df65) (by decide)
    exact .move x val reg ip op
  · obtain ⟨x,val,reg,ip,op⟩ := registeredMove (pc := 0x2000df69) (by decide)
    exact .move x val reg ip op
  · obtain ⟨x,val,reg,ip,op⟩ := registeredMove (pc := 0x2000df6d) (by decide)
    exact .move x val reg ip op
  · obtain ⟨x,val,reg,ip,op⟩ := registeredMove (pc := 0x2000df71) (by decide)
    exact .move x val reg ip op
  · obtain ⟨x,val,reg,ip,op⟩ := registeredMove (pc := 0x2000df75) (by decide)
    exact .move x val reg ip op
  · obtain ⟨x,val,reg,ip,op⟩ := registeredMove (pc := 0x2000df7a) (by decide)
    exact .move x val reg ip op
  · obtain ⟨x,val,reg,ip,op⟩ := registeredMove (pc := 0x2000df7f) (by decide)
    exact .move x val reg ip op
  · obtain ⟨x,val,reg,ip,op⟩ := registeredMove (pc := 0x2000df84) (by decide)
    exact .move x val reg ip op

private theorem stable (pc) (member : pc ∈ Serialize.rows.map _root_.Crypto.BlockRow.pc) :
    ∃ row, HkdfBody.table.lookup pc.toNat = some row ∧ ∀ k, .reg 4 ∉ (row.effect k).components := by
  change pc ∈ [0x2000df0d,0x2000df14,0x2000df1b,0x2000df1d,0x2000df1f,0x2000df26,0x2000df28,0x2000df2f,0x2000df31,0x2000df39,0x2000df3c,0x2000df44,0x2000df47,0x2000df4f,0x2000df52,0x2000df5a,0x2000df5d,0x2000df65,0x2000df69,0x2000df6d,0x2000df71,0x2000df75,0x2000df7a,0x2000df7f,0x2000df84] at member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals exact ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩

/-- Every byte in the outer preparation scratch region belongs to the wrapper stack. -/
theorem scratchInside {e ret initial c a} (v : EntryView e.after initial) (call : CryptoCall .hkdf e ret)
    (stk : Stack.Valid initial Wrapper.extract.stackBudget) (sp : stackPtr c = stackPtr initial - 528)
    (hit : ∃ region ∈ Suffix.Outer.Prepare.writes c, region.Contains a) : callFrame .extract e a := by
  obtain ⟨region,member,covers⟩ := hit
  obtain rfl : region = ⟨(stackPtr c - 400).toNat,128⟩ := by
    simpa only [Suffix.Outer.Prepare.writes,Vector.mem_mk,List.mem_toArray,List.mem_cons,List.not_mem_nil,or_false] using member
  have addr : stackPtr c - 400 = stackPtr initial - BitVec.ofNat 64 928 := by rw [sp,BitVec.sub_sub]; rfl
  have start := P256.Proofs.Program.stack_sub_toNat stk (offset := 928) (by decide)
  change (stackPtr c - 400).toNat ≤ a ∧ a < (stackPtr c - 400).toNat + 128 at covers
  rw [addr,start] at covers
  have eq : stackPtr initial = stackPtr e.after := v.registers .rsp
  have top : (stackPtr e.after).toNat + 8 = (stackPtr e.before).toNat := call.stack
  have room : Wrapper.extract.stackBudget ≤ (stackPtr initial).toNat := stk.2.2.1
  refine .inr (.inl ?_)
  rw [← eq] at top ⊢
  change (stackPtr initial).toNat - Wrapper.extract.stackBudget ≤ a ∧ a < (stackPtr initial).toNat
  change (stackPtr initial).toNat - 928 ≤ a ∧ a < (stackPtr initial).toNat - 928 + 128 at covers
  have : 928 ≤ Wrapper.extract.stackBudget := by decide
  omega

/-- Pair each of the 25 serializer instructions, including the eight stack stores. -/
theorem serialize {e : Edge} {h ret state initial f g n m c s args}
    (v : EntryView e.after initial) (facts : CallFacts .extract args v h ret state)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (pre : CalleePre c (returnBoundary initial) 0x2000dd90 144 176 1264)
    (sp : stackPtr c = stackPtr initial - 528) (selected : Sel v s)
    (st : Suffix.State c (returnBoundary initial) s) (rip : s.RIP = 0x2000df0d) :
    ∃ t, Sel v t ∧ Suffix.State c (returnBoundary initial) t ∧ (Serialize.effect s).Holds s t := by
  obtain ⟨tick,cov⟩ := selected
  have outside : ∀ ip : Nat, 0x2000df0d ≤ ip → ip ≤ 0x2000df89 →
      BitVec.ofNat 64 ip ≠ (returnBoundary initial).rip := by
    intro ip low high
    exact boundary_ne_program pre.outerBoundary
      (by simpa only [BitVec.add_zero] using code_span ip 1 (by omega) (by omega) 0 (by decide))
  obtain ⟨t,steps,ready,_,held,trace⟩ := Serialize.run_checked _ outside _ registered.restrict s
    (supportedMachine_readyToStep st.running.machine) (Serialize.code st.running.loaded) (serialize_pre pre st rip)
  have written := serialize_writes pre st
  have paired := stackBlockPrefix (w := .extract) (by decide) v facts.reached facts.endpoint facts.call facts.machine
    facts.valid facts.footprint src Serialize.rows classified stable cov.1 (trace.mono (by
      rintro a ⟨w,hw,hit⟩
      apply scratchInside v facts.call (stackOfValid .extract facts.valid) sp
      apply written w.component _ a hit
      exact List.mem_append_left _ (List.mem_map.mpr ⟨w,hw,rfl⟩))) (depth := 936)
    (by rw [st.rsp,sp,BitVec.sub_sub]; rfl) (by decide) (by decide) cov.2
  refine ⟨t,⟨tick+25,cov.1.trans steps,paired⟩,state_of_local pre st steps ready held.agrees written ?_,held⟩
  intro component member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp [Serialize.effect, Effect.components, Write.component, Operand.component]

end ProvableZdr.Gate.Proof.Crypto.HkdfRows.Extract.Finalizer
