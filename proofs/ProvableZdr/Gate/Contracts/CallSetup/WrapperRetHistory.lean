import ProvableZdr.Gate.Contracts.CallSetup.WrapperFirst
import ProvableZdr.Gate.Contracts.CallSetup.WrapperBackward
import ProvableZdr.Gate.Contracts.CallSetup.RetOrigin

namespace ProvableZdr.Gate.Proof.CallSetup
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUserProofs.Bridge X86 X86Proofs X86.UserProcess

set_option maxRecDepth 8192 in
private theorem outside_prelude (p : SyscallPrelude) (member : p ∈ measuredPreludes) :
    ¬(p.issue + 2 ∈ p.sites ∨ p.issue + 2 = p.issue) := by
  simp only [measuredPreludes,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

/-- Starting at an actual measured wrapper RET, use its current frame to
recover the still-unmatched CALL and the first issue and reply of that
invocation. A child-free caller is sufficient throughout the prelude.
The reply itself may block and a later decision may resume the parent. -/
theorem wrapper_ret_history (p : SyscallPrelude) (measured : p ∈ measuredPreludes)
    {h s w i u es f older} {dest caller : BitVec 64} (inv : Invariant installed h s w)
    (sel : Control.selected s) (retPC : s.RIP = p.issue + (2 : BitVec 64)) (step : Engine.step P s (.run i) = .next u es)
    (landed : parentAt u dest) (head : callStack h = f :: older) (saved : SlotSaved s f) (top : stackPtr s = f.slot)
    (previous : previousStart dest.toNat = some caller.toNat) (direct : gateCallLength caller.toNat = some 5)
    (target : relativeBranchAt caller.toNat = some p.entry) (outside : ¬ChildWindow caller.toNat)
    (lo : 0x408000 ≤ f.slot.toNat) (hi : f.slot.toNat + 8 ≤ 0x554728) :
    ∃ pre body c, h = pre ++ f.edge :: body ∧ Invariant installed pre f.edge.before c ∧
      f.edge.before.RIP = caller ∧ callStack pre = older ∧ FrameInterval body [] ∧
      FirstWrapperReply p f body s ∧ stackTop s = dest ∧ stackPtr u = stackPtr f.edge.before := by
  rcases f with ⟨⟨k,d,a,events⟩,length⟩
  let push : Edge := ⟨k,d,a,events⟩
  have loc : WrapperRetSite s.RIP := retPC ▸ p.retSite
  obtain ⟨pre,body,c,j,split,depth,interval,src,choice,active,ordinary,position,_,_,value,sp⟩ :=
    ret_origin_of_slot inv sel loc.1 loc.2.1 loc.2.2 step landed head saved top
  have ip : k.RIP = caller := BitVec.toNat_inj.mp (Option.some.inj (position.symm.trans previous))
  have member : (⟨push,length⟩ : CallFrame) ∈ callStack h := head ▸ List.mem_cons_self
  obtain ⟨_,_,_,_,_,len⟩ := callStack_origin member
  have measuredLen : gateCallLength k.RIP.toNat = some length := len
  have width := Option.some.inj (measuredLen.symm.trans (ip ▸ direct))
  change d = .run j at choice
  change Ordinary pid1 k j a at ordinary
  change h = pre ++ ⟨k,d,a,events⟩ :: body at split
  subst length
  subst d
  have exactPush := (last_segment (e := ⟨k,.run j,a,events⟩) (split ▸ inv.reached)).1
  have none : events = [] := (Step.Result.next.inj (exactPush.symm.trans ordinary.step)).2
  subst events
  have solo := dispatcher_solo src.endpoint active (ip ▸ outside)
  have left : ¬(s.RIP ∈ p.sites ∨ s.RIP = p.issue) := retPC ▸ outside_prelude p measured
  have episode := wrapper_first_issue_reply p (split ▸ inv) solo ordinary (ip ▸ direct) (ip ▸ target) lo hi sel left
  exact ⟨pre,body,c,split,src,ip,depth,interval,episode,value,sp⟩

/-- The getrandom continuation pins the pushing CALL and its main dispatcher
slot. The backward reconstruction takes its frame at RET; no earlier CALL,
issue, first reply or handler outcome is an input. -/
theorem getrandom_ret_history {h s w i u es f older} (inv : Invariant installed h s w)
    (sel : Control.selected s) (ip : s.RIP = 0x400157) (step : Engine.step P s (.run i) = .next u es)
    (landed : parentAt u 0x401458) (head : callStack h = f :: older) (saved : SlotSaved s f) (top : stackPtr s = f.slot) :
    ∃ pre body c, h = pre ++ f.edge :: body ∧ Invariant installed pre f.edge.before c ∧
      f.edge.before.RIP = 0x401453 ∧ callStack pre = older ∧ FrameInterval body [] ∧
      FirstWrapperReply getrandomPrelude f body s ∧ stackPtr s = 0x4479c8 ∧
      Readable s.external (stackPtr s) 8 ∧ stackTop s = 0x401458 ∧ stackPtr u = 0x4479d0 := by
  have loc : WrapperRetSite s.RIP := by rw [ip]; unfold WrapperRetSite; decide +kernel
  obtain ⟨_,_,_,_,_,_,_,src,_,active,_,prev,_,read,_,_⟩ :=
    ret_origin_of_slot inv sel loc.1 loc.2.1 loc.2.2 step landed head saved top
  have caller : f.edge.before.RIP = 0x401453 :=
    BitVec.toNat_inj.mp (Option.some.inj (prev.symm.trans wrapper_previous_calls.1))
  have stack := src.endpoint.refined.machine.dispatcher.stack _ (Control.activeContext active.1 active.2)
    (.inl (by change 0x4011b1 ≤ f.edge.before.RIP.toNat ∧ f.edge.before.RIP.toNat ≤ 0x4057e4; rw [caller]; decide))
  have sp : stackPtr f.edge.before = 0x4479d0 := BitVec.toNat_inj.mp stack
  have slot : f.slot = 0x4479c8 := by change stackPtr f.edge.before - 8 = _; rw [sp]; rfl
  obtain ⟨pre,body,c,split,arch,pc,depth,interval,episode,value,restored⟩ :=
    wrapper_ret_history getrandomPrelude (by simp [measuredPreludes]) inv sel ip step landed head saved top
      (caller := 0x401453) wrapper_previous_calls.1 (by decide +kernel) (by decide +kernel)
      (by decide) (by rw [slot]; decide) (by rw [slot]; decide)
  exact ⟨pre,body,c,split,arch,pc,depth,interval,episode,top.trans slot,read,value,restored.trans sp⟩

end ProvableZdr.Gate.Proof.CallSetup
