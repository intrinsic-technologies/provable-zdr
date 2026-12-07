import ProvableZdr.Gate.Census.Prov.RootStack

namespace ProvableZdr.Gate.Proof.Census.Prov
open Spec Spec.Gate LinuxUser LinuxUser.Machine CallSetup FrameTable X86Proofs

private theorem recordSites : ∀ pc ∈ gateDirectSources 0x400014,
    0x400980 ≤ pc ∧ pc < 0x4011a0 ∧ frameOf pc = .rel 0xffffffffffffffa8 .main := by decide +kernel

/-- Exact return slots at a wrapper called directly by the phase body. The
stack pivot separates the two main-stack words from the phase-stack words. -/
theorem phaseSlots_of_rows (rows : RootRows) (cont : RootContinuations) {h s w f off}
    (inv : Invariant installed h s w) (past : PriorTransfers h)
    (archive : ∀ pre e post, h = pre ++ e :: post →
      MachineInv e.before ∧ LiveFrames pre e.before ∧ StackAndSwitch pre e.before)
    (head : (callStack h).head? = some f) (body : frameOf f.edge.before.RIP.toNat = .rel off .phase) :
    ∃ phase record boot, callStack h = [f,phase,record,boot] ∧
      phase.slot = 0x447ff8 ∧ record.slot = 0x44bf98 ∧ boot.slot = 0x44bff8 := by
  have machines : ∀ e ∈ h, MachineInv e.before := by
    intro e mem
    obtain ⟨pre,post,split⟩ := List.append_of_mem mem
    exact (archive _ _ _ split).1
  obtain ⟨phase,record,base,pre,post,stack,phaseSlot,_,_,call,split,frames⟩ :=
    mainFrames_at_phaseCaller inv past machines head body (fun a e b eq => (archive a e b eq).2.2)
  have member : record ∈ callStack h := by simp [stack]
  obtain ⟨_,_,_,on,_,_⟩ := callStack_origin member
  obtain ⟨lo,hi,spec⟩ := recordSites _ call
  obtain ⟨v,src⟩ := inv.prefix pre.length record.edge (by simp [split])
  have before : Invariant installed pre record.edge.before v := by simpa [split] using src
  have prior : PriorTransfers pre := by
    intro a e b eq
    exact past (pre := a) (post := b ++ record.edge :: post) (by simp [split,eq])
  obtain ⟨boot,root,slot⟩ := gateMainRoot_of_rows rows cont before prior
    (fun a e b eq => archive a e (b ++ record.edge :: post) (by simp [split,eq])) on lo hi
  have aligned := (archive _ _ _ split).2.2.visible _ (Control.activeContext on.1 on.2)
  change AlignedAtSpec (frameOf record.edge.before.RIP.toNat) (callStack pre) _ at aligned
  rw [spec] at aligned
  obtain ⟨g,tail,headStack,sp,_,_,_,_⟩ := aligned
  obtain ⟨rfl,_⟩ := List.cons.inj (headStack.symm.trans root)
  have address : record.slot = 0x44bf98 := by
    change stackPtr record.edge.before - 8 = _
    change stackPtr record.edge.before = _ at sp
    rw [sp,slot]
    rfl
  exact ⟨phase,record,_,by simpa only [← frames,root] using stack,phaseSlot,address,slot⟩

end ProvableZdr.Gate.Proof.Census.Prov
