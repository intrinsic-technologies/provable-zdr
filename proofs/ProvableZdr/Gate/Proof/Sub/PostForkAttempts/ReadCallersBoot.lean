import ProvableZdr.Gate.Proof.Sub.PostForkAttempts.InterleavingLive
import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.ActivationRows
import ProvableZdr.Gate.Contracts.Launch.WaitCallRegisters

namespace ProvableZdr.Gate.Proof.Sub.PostForkAttempts
open Spec Spec.Gate LinuxUser LinuxUser.Machine CallSetup Census Sub.Kept Pid1FdSources

/-- Read the issue PC of a measured pending or blocked syscall from its number. -/
theorem issuePC_of_call {h s w task en} (inv : Invariant installed h s w)
    (found : s.external.task? pid1 = some task) (saved : Pid1OpenSites.Launch.Saved task.phase en)
    {nr pc : Nat} (num : (Engine.syscallNumber en.context).toNat = nr)
    (rows : ∀ x ∈ Coverage.syscallRows, x.2 = nr → x.1 = pc) :
    (Pid1Prov.savedIssueContext en).RIP.toNat = pc := by
  have measured : Coverage.MeasuredEntry en := saved.elim (inv.machineInv.pid1Ctx.pending found)
    (fun ⟨_,ph⟩ => inv.machineInv.pid1Ctx.blocked found ph)
  obtain ⟨site,ret,regs,_⟩ := measured
  change (en.returnPoint.rip - 2).toNat = _
  rw [ret]
  change (site + 2 - 2).toNat = _
  rw [BitVec.add_sub_cancel]
  exact rows _ regs.row num

/-- The parent's ACTIVE store precedes its successful fork. -/
theorem activatedAfterFork {h s w i q tid} (inv : Invariant installed h s w)
    (active : Pid1OpenSites.Launch.Active h i q) (child : q.child = some tid) : Activated h := by
  obtain ⟨_,_,f,member,c,call,pid,nr,_⟩ := (inv.endpoint.refined.attempts.processes i q active.2).child tid child
  have inH : f ∈ h := List.mem_of_mem_take (List.mem_of_mem_drop member)
  obtain ⟨pre,tail,cut⟩ := List.append_of_mem inH
  obtain ⟨_,_,before,_⟩ := cutInv inv cut
  obtain ⟨task,en,found,saved,num,_⟩ := pid1_call_entry call pid
  have ip := issuePC_of_call before found saved (num.symm.trans nr) (pc := 0x400214) (by decide +kernel)
  obtain ⟨p,mem,lo,hi,chain⟩ := covers_sound (by decide +kernel : covers MTruncate.armPath.live 0x400214 [] = true)
    (List.nil_prefix (l := callSites pre))
  obtain ⟨x,there,act⟩ := activated_on_arm before before.sourceFacts
    (.inr ⟨task,en,found,saved.imp_right Or.inl,rfl⟩) ⟨p,mem,ip ▸ lo,ip ▸ hi,chain⟩
  exact ⟨x,cut ▸ List.mem_append_left _ there,act⟩

private abbrev bootReads := (privconst% ProvableZdr.Gate.Proof.Sub.Pid1FdSources.ActivationRows
  ProvableZdr.Gate.Proof.Sub.Pid1FdSources.early)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
/-- The three reads issued by bootstrap cannot occur in an attempt with a fork. -/
theorem noBootRead {h s w ctx caller} (inv : Invariant installed h s w) (act : Activated h)
    (here : Here s ctx) (ip : ctx.RIP.toNat = 0x4000ce) (chain : [caller] <+: callSites h)
    (boot : caller ∈ [0x4005ab,0x4009e9,0x400a4b]) : False := by
  have live : ∃ p ∈ bootReads.live, onSpan h ctx p := ⟨⟨0x4000c0,0x4000d0,[caller]⟩,
    by simp only [List.mem_cons,List.mem_nil_iff,or_false] at boot; rcases boot with rfl | rfl | rfl <;> decide,
    by change 0x4000c0 ≤ ctx.RIP.toNat; omega,by change ctx.RIP.toNat ≤ 0x4000d0; omega,chain⟩
  have closed : bootReads.closed = true := (privconst% ProvableZdr.Gate.Proof.Sub.Pid1FdSources.ActivationRows
    ProvableZdr.Gate.Proof.Sub.Pid1FdSources.closed)
  obtain ⟨pre,e,_,rest,i,cut,prior,_,sel,anchor,_,_,stay,_⟩ := Row.holds_of_regs _ closed
    (fun _ m => nomatch m) rfl (fun _ m => nomatch m) inv (Kept.parts_of_src inv.sourceFacts) (fun sp => Kept.parts_of_src (src_at inv.sourceFacts sp)) _ here live
  rcases anchor with ⟨_,p,mem,lo,hi,_⟩ | ⟨p,bad,_⟩
  · obtain rfl := List.mem_singleton.mp mem
    have pc : e.before.RIP.toNat = 0x400000 := Nat.le_antisymm hi lo
    apply (privconst% ProvableZdr.Gate.Proof.Sub.Pid1FdSources.ActivationRows
      ProvableZdr.Gate.Proof.Sub.Pid1FdSources.entry_before_activation) prior prior.sourceFacts sel pc
    exact activated_before_row cut (fun eq => by rw [eq] at pc; contradiction)
      (L := bootReads.live ++ bootReads.anchors) (by decide) stay act
  · cases bad

end ProvableZdr.Gate.Proof.Sub.PostForkAttempts
