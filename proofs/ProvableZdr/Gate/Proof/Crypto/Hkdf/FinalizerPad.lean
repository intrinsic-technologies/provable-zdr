import ProvableZdr.Gate.Proof.Crypto.Hkdf.RegisteredBlocks
import ProvableZdr.Gate.Proof.Crypto.Hkdf.FinalizerSerialize
import ProvableZdr.Gate.CryptoBridge.Walk.StackLoad
import ProvableZdr.Gate.CryptoBridge.Walk.TracedMove
import ProvableZdr.Gate.CryptoBridge.Walk.HkdfScalarStores.Page005

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

namespace ProvableZdr.Gate.Proof.Crypto.HkdfRows.Extract.Finalizer
open Prelude X86 X86.Machine X86.UserProcess X86Proofs CryptoBridge LinuxUser LinuxUserProofs
open Hkdf.Proofs Hkdf.Spec.Program Common.Machine Spec Spec.Gate
open Standard.Finalize Standard.Finalize.Suffix.Outer.Prepare
attribute [local instance] bodyBindings

private theorem markRegistered : _root_.Crypto.BlockRow.Checked HkdfBody.table.guardedRamWrites? Pad.Mark.rows := by
  check_block_rows Pad.Mark.rows

private theorem lengthSequence : RegisterEffect.Sequence HkdfBody.table 3 0x2000dfb1 GuardOp.live 0x2000dfbe GuardOp.live := by
  apply RegisterEffect.Sequence.cons (action := .write (fun _ => False)) (target := 0x2000dfb5) (after := fun _ => False)
    (by check_register_row) (fun _ h => h)
  apply RegisterEffect.Sequence.cons (action := .write GuardOp.live) (target := 0x2000dfbb) (after := GuardOp.live)
    (by check_register_row) (fun _ h => h)
  exact .cons (action := .keep) (by check_register_row) (fun _ h => h) .stop

private theorem markPrefix {e : Edge} {h ret state initial f g n m s tick args}
    (v : EntryView e.after initial) (facts : CallFacts .extract args v h ret state)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (cov : Covered v tick s) (rip : s.RIP = 0x2000df89) (sp : stackPtr s = stackPtr initial-936)
    (trace : _root_.Crypto.StoreTrace HkdfBody.table.guardedRamWrites? (returnBoundary initial) s 9
      (fun a => callFrame .extract e a.toNat)) :
    RegisterEffect.AtPC HkdfBody.table (callFrame .extract e) (returnBoundary initial) v.watch initial (runnerRAM v)
      e.after (tick+9) 0x2000dfc6 GuardOp.live := by
  let load : ScalarLoad := ⟨0x2000df89,8,.sib 4 none 0 (.d32 208),64,0⟩
  have registeredLoad : load.Registered HkdfBody.table := by
    dsimp [load]
    apply ScalarLoad.register rfl ⟨rfl,rfl,?_,?_⟩ rfl
    all_goals funext state; rfl
  have loaded := RegisterEffect.AtPC.stackLoadAtDepth (w := .extract) (by decide) v facts.reached facts.endpoint
    facts.call facts.machine facts.valid facts.footprint src load registeredLoad (locateAt cov rip (depth := 936) sp)
    (displacement := 208) (offset := 728) (fun _ => rfl) rfl (by decide) (by decide) (by decide)
  have atLoad : RegisterEffect.AtPC HkdfBody.table (callFrame .extract e) (returnBoundary initial) v.watch initial
      (runnerRAM v) e.after (tick+1) 0x2000df91 GuardOp.live := ⟨loaded.paired,fun here => (loaded.position here).1⟩
  have marker := RegisterEffect.AtPC.moveFromTrace (w := .extract) (by decide) v facts.reached facts.endpoint facts.call
    facts.machine facts.valid facts.footprint src cov.1 trace (j := 1) (by decide) _
    (HkdfBody.registeredScalarStores005 (List.getElem_mem (l := HkdfBody.scalarStores005) (n := 33) (by decide))) rfl atLoad
  have firstZero := RegisterEffect.AtPC.moveFromTrace (w := .extract) (by decide) v facts.reached facts.endpoint facts.call
    facts.machine facts.valid facts.footprint src cov.1 trace (j := 2) (by decide) _
    (HkdfBody.registeredScalarStores005 (List.getElem_mem (l := HkdfBody.scalarStores005) (n := 34) (by decide))) rfl marker
  have secondZero := RegisterEffect.AtPC.moveFromTrace (w := .extract) (by decide) v facts.reached facts.endpoint facts.call
    facts.machine facts.valid facts.footprint src cov.1 trace (j := 3) (by decide) _
    (HkdfBody.registeredScalarStores005 (List.getElem_mem (l := HkdfBody.scalarStores005) (n := 35) (by decide))) rfl firstZero
  have lastZero := RegisterEffect.AtPC.moveFromTrace (w := .extract) (by decide) v facts.reached facts.endpoint facts.call
    facts.machine facts.valid facts.footprint src cov.1 trace (j := 4) (by decide) _
    (HkdfBody.registeredScalarStores005 (List.getElem_mem (l := HkdfBody.scalarStores005) (n := 36) (by decide))) rfl secondZero
  have length := lengthSequence.run (w := .extract) (by decide) v facts.reached facts.endpoint facts.call facts.machine
    facts.valid facts.footprint src (tick := tick+5) lastZero
  have stored := RegisterEffect.AtPC.moveFromTrace (w := .extract) (by decide) v facts.reached facts.endpoint facts.call
    facts.machine facts.valid facts.footprint src cov.1 trace (j := 8) (by decide) _
    (HkdfBody.registeredScalarStores005 (List.getElem_mem (l := HkdfBody.scalarStores005) (n := 37) (by decide))) rfl length
  exact stored

private theorem registered : _root_.Crypto.BlockRow.Checked HkdfBody.table.guardedRamWrites? Pad.Copy.runRows := by
  exact HkdfRows.Standard.Finalize.Suffix.Outer.Prepare.Pad.Copy.runRows_registered

private theorem classified (pc) (member : pc ∈ Pad.Copy.runRows.map _root_.Crypto.BlockRow.pc) :
    StackBlockRow HkdfBody.table 128 pc := by
  change pc ∈ [0x2000dfc6,0x2000dfcb,0x2000dfd0,0x2000dfd5,0x2000dfda,0x2000dfdf,0x2000dfe4,0x2000dfe9,0x2000dfee,0x2000dff3,0x2000dff8,0x2000dffd,0x2000e002,0x2000e007,0x2000e00c,0x2000e011,0x2000e016] at member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨x,val,reg,ip,op⟩ := registeredMove (pc := 0x2000dfc6) (by decide)
    exact .move x val reg ip op
  · exact .load ⟨0x2000dfcb,5,.sib 4 none 0 (.d8 120),64,0⟩
      (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) rfl 120 (by decide) (fun _ => rfl)
  · obtain ⟨x,val,reg,ip,op⟩ := registeredMove (pc := 0x2000dfd0) (by decide)
    exact .move x val reg ip op
  · exact .load ⟨0x2000dfd5,5,.sib 4 none 0 (.d8 112),64,0⟩
      (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) rfl 112 (by decide) (fun _ => rfl)
  · obtain ⟨x,val,reg,ip,op⟩ := registeredMove (pc := 0x2000dfda) (by decide)
    exact .move x val reg ip op
  · exact .load ⟨0x2000dfdf,5,.sib 4 none 0 (.d8 104),64,0⟩
      (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) rfl 104 (by decide) (fun _ => rfl)
  · obtain ⟨x,val,reg,ip,op⟩ := registeredMove (pc := 0x2000dfe4) (by decide)
    exact .move x val reg ip op
  · exact .load ⟨0x2000dfe9,5,.sib 4 none 0 (.d8 96),64,0⟩
      (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) rfl 96 (by decide) (fun _ => rfl)
  · obtain ⟨x,val,reg,ip,op⟩ := registeredMove (pc := 0x2000dfee) (by decide)
    exact .move x val reg ip op
  · exact .load ⟨0x2000dff3,5,.sib 4 none 0 (.d8 88),64,0⟩
      (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) rfl 88 (by decide) (fun _ => rfl)
  · obtain ⟨x,val,reg,ip,op⟩ := registeredMove (pc := 0x2000dff8) (by decide)
    exact .move x val reg ip op
  · exact .load ⟨0x2000dffd,5,.sib 4 none 0 (.d8 80),64,0⟩
      (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) rfl 80 (by decide) (fun _ => rfl)
  · obtain ⟨x,val,reg,ip,op⟩ := registeredMove (pc := 0x2000e002) (by decide)
    exact .move x val reg ip op
  · exact .load ⟨0x2000e007,5,.sib 4 none 0 (.d8 72),64,0⟩
      (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) rfl 72 (by decide) (fun _ => rfl)
  · obtain ⟨x,val,reg,ip,op⟩ := registeredMove (pc := 0x2000e00c) (by decide)
    exact .move x val reg ip op
  · exact .registers (next := 0x2000e016) (action := .keep) (by check_register_row) (fun _ h => h)
  · exact .registers (next := 0x2000e01b) (action := .keep) (by check_register_row) (fun _ h => h)

private theorem stable (pc) (member : pc ∈ Pad.Copy.runRows.map _root_.Crypto.BlockRow.pc) :
    ∃ row, HkdfBody.table.lookup pc.toNat = some row ∧ ∀ k, .reg 4 ∉ (row.effect k).components := by
  change pc ∈ [0x2000dfc6,0x2000dfcb,0x2000dfd0,0x2000dfd5,0x2000dfda,0x2000dfdf,0x2000dfe4,0x2000dfe9,0x2000dfee,0x2000dff3,0x2000dff8,0x2000dffd,0x2000e002,0x2000e007,0x2000e00c,0x2000e011,0x2000e016] at member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals exact ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩

/-- Pair all marker, count, and copy steps to the outer compression call. -/
theorem pad {e : Edge} {h ret state initial f g n m c s args}
    (v : EntryView e.after initial) (facts : CallFacts .extract args v h ret state)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (pre : CalleePre c (returnBoundary initial) 0x2000dd90 144 176 1264)
    (sp : stackPtr c = stackPtr initial - 528) (selected : Sel v s)
    (st : Suffix.State c (returnBoundary initial) s) (rip : s.RIP = 0x2000df89) :
    ∃ a t, Sel v t ∧ Suffix.State c (returnBoundary initial) t ∧
      (Pad.Mark.effect s).Holds s a ∧ (Pad.Copy.effect a).Holds a t := by
  obtain ⟨tick,cov⟩ := selected
  obtain ⟨a,t,markSteps,copySteps,ready,_,mark,copy,markTrace,copyTrace⟩ :=
    Pad.run_traced _ pre.outerBoundary _ _ markRegistered registered.restrict
      (supportedMachine_readyToStep st.running.machine) (Pad.code st.running.loaded) (pad_pre pre st rip)
  have depth : stackPtr s = stackPtr initial - 936 := by rw [st.rsp,sp,BitVec.sub_sub]; rfl
  have written := pad_writes pre st mark
  have afterMark := markPrefix v facts src cov rip depth (markTrace.mono (by
    rintro addr ⟨w,hw,hit⟩
    apply scratchInside v facts.call (stackOfValid .extract facts.valid) sp
    apply written w.component (List.mem_append_left _ _) addr hit
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨w,hw,rfl⟩))))
  have spA : stackPtr a = stackPtr s := mark.agrees.read (n := 64) (r := 4)
    (by simp [Pad.Mark.effect, Effect.components, Write.component, Operand.component])
  have atA := cov.1.trans markSteps
  have paired := stackBlockPrefix (w := .extract) (by decide) v facts.reached facts.endpoint facts.call facts.machine
    facts.valid facts.footprint src Pad.Copy.runRows classified stable atA (copyTrace.mono (by
      rintro addr ⟨w,hw,hit⟩
      apply scratchInside v facts.call (stackOfValid .extract facts.valid) sp
      apply written w.component (List.mem_append_right _ _) addr hit
      exact List.mem_append_left _ (List.mem_map.mpr ⟨w,hw,rfl⟩))) (depth := 936)
    (spA.trans depth) (by decide) (by decide) afterMark.paired
  refine ⟨a,t,⟨_,atA.trans copySteps,paired⟩,state_of_local pre st (markSteps.trans copySteps) ready
    (mark.agrees.trans copy.agrees) written ?_,mark,copy⟩
  intro component member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp [Pad.Mark.effect, Pad.Copy.effect, Effect.components, Write.component, Operand.component]

end ProvableZdr.Gate.Proof.Crypto.HkdfRows.Extract.Finalizer
