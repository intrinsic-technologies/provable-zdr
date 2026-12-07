import ProvableZdr.Gate.Census.Prov.PhaseSlots
import ProvableZdr.Gate.Census.Prov.RootCheck

namespace ProvableZdr.Gate.Proof.Census.Prov
open Spec Spec.Gate LinuxUser LinuxUser.Machine CallSetup FrameTable

abbrev FrameArchive (h : List Edge) : Prop := ∀ pre e post, h = pre ++ e :: post →
  MachineInv e.before ∧ LiveFrames pre e.before ∧ StackAndSwitch pre e.before

private theorem beforeCaller {h s w f} (inv : Invariant installed h s w) (past : PriorTransfers h)
    (archive : FrameArchive h) (head : (callStack h).head? = some f) :
    ∃ pre v, Invariant installed pre f.edge.before v ∧ PriorTransfers pre ∧ FrameArchive pre ∧
      Control.selected f.edge.before ∧ AlignedAt (callStack pre) (ThreadContext.capture f.edge.before) ∧
      callStack h = f :: callStack pre := by
  obtain ⟨tail,shape⟩ := List.head?_eq_some_iff.mp head
  obtain ⟨pre,post,split,_,old,_⟩ := callStack_interval (above := []) shape
  obtain ⟨_,_,_,on,_,_⟩ := callStack_origin (List.mem_of_head? head)
  obtain ⟨v,src⟩ := inv.prefix pre.length f.edge (by simp [split])
  refine ⟨pre,v,by simpa [split] using src,?_,?_,on,
    (archive _ _ _ split).2.2.visible _ (Control.activeContext on.1 on.2),by rw [shape,old]⟩
  · intro a e b eq
    exact past (pre := a) (post := b ++ f.edge :: post) (by simp [split,eq])
  · intro a e b eq
    exact archive a e (b ++ f.edge :: post) (by simp [split,eq])

private theorem phaseCaller_slot {h s w f} (inv : Invariant installed h s w) (past : PriorTransfers h)
    (archive : FrameArchive h) (head : (callStack h).head? = some f)
    (spec : frameOf f.edge.before.RIP.toNat = .rel 0xfffffffffffff9d8 .phase) :
    f.slot = 0x4479c8 := by
  obtain ⟨_,_,_,_,_,_,aligned,_⟩ := beforeCaller inv past archive head
  change AlignedAtSpec (frameOf f.edge.before.RIP.toNat) _ _ at aligned
  rw [spec] at aligned
  obtain ⟨g,_,_,sp,phase,_,_,_⟩ := aligned
  obtain ⟨_,_,_,_,slot,_,_⟩ := phase rfl
  change f.edge.before.regValue .rsp = _ at sp
  change f.edge.before.regValue .rsp - 8 = _
  rw [sp,slot]; rfl

/-- Calls from the body of gate_cleanup run on the post-retirement stack.
The only older return word belongs to the cleanup pivot. -/
theorem cleanupCallerFrames {h s w f} (inv : Invariant installed h s w) (past : PriorTransfers h)
    (archive : FrameArchive h) (head : (callStack h).head? = some f)
    (lo : 0x4005f0 ≤ f.edge.before.RIP.toNat) (hi : f.edge.before.RIP.toNat < 0x400980)
    (spec : frameOf f.edge.before.RIP.toNat = .rel 0xffffffffffffffb8 .shared) :
    ∃ g, callStack h = [f,g] ∧ g.slot = 0x44dff8 ∧ f.slot = 0x44dfa8 ∧
      f.edge.before.regValue .rsp = 0x44dfb0 := by
  obtain ⟨pre,v,prior,earlier,history,on,aligned,stack⟩ := beforeCaller inv past archive head
  obtain ⟨g,only,slot⟩ := cleanupRoot_of_rows checkedRootRows checkedRootContinuations prior earlier history on lo hi
  change AlignedAtSpec (frameOf f.edge.before.RIP.toNat) _ _ at aligned
  rw [spec] at aligned
  obtain ⟨g',tail,shape,sp,_,_,_,_⟩ := aligned
  obtain ⟨rfl,_⟩ := List.cons.inj (shape.symm.trans only)
  change f.edge.before.regValue .rsp = _ at sp
  rw [slot] at sp
  exact ⟨_,by rw [stack,only],slot,by change f.edge.before.regValue .rsp - 8 = _; rw [sp]; rfl,sp⟩

/-- A call from Request.cleanup has an additional helper frame below it, and
the complete remaining stack is that of the phase invocation. -/
theorem requestCallerFrames {h s w f} (inv : Invariant installed h s w) (past : PriorTransfers h)
    (archive : FrameArchive h) (head : (callStack h).head? = some f)
    (lo : 0x400400 ≤ f.edge.before.RIP.toNat) (hi : f.edge.before.RIP.toNat < 0x400510)
    (spec : frameOf f.edge.before.RIP.toNat = .rel 0xffffffffffffffc8 .shared) :
    ∃ g phase record boot, callStack h = [f,g,phase,record,boot] ∧ f.slot = 0x447988 ∧
      g.slot = 0x4479c8 ∧ phase.slot = 0x447ff8 ∧ record.slot = 0x44bf98 ∧ boot.slot = 0x44bff8 ∧
      f.edge.before.regValue .rsp = 0x447990 := by
  obtain ⟨pre,v,prior,earlier,history,on,aligned,stack⟩ := beforeCaller inv past archive head
  obtain ⟨g,rest,base,call⟩ := requestCleanupCaller_of_rows checkedRootRows checkedRootContinuations
    prior earlier history on lo hi
  have top : (callStack pre).head? = some g := by rw [base]; rfl
  have sites : ∀ pc ∈ gateDirectSources 0x400400, frameOf pc = .rel 0xfffffffffffff9d8 .phase := by decide +kernel
  have body := sites _ call
  obtain ⟨phase,record,boot,frames,ph,main,root⟩ :=
    phaseSlots_of_rows checkedRootRows checkedRootContinuations prior earlier history top body
  have slot := phaseCaller_slot prior earlier history top body
  change AlignedAtSpec (frameOf f.edge.before.RIP.toNat) _ _ at aligned
  rw [spec] at aligned
  obtain ⟨g',tail,shape,sp,_,_,_,_⟩ := aligned
  obtain ⟨rfl,_⟩ := List.cons.inj (shape.symm.trans base)
  change f.edge.before.regValue .rsp = _ at sp
  rw [slot] at sp
  exact ⟨_,_,_,_,by rw [stack,frames],by change f.edge.before.regValue .rsp - 8 = _; rw [sp]; rfl,slot,ph,main,root,sp⟩

end ProvableZdr.Gate.Proof.Census.Prov
