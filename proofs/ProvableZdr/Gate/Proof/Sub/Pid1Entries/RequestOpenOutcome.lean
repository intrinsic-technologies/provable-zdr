import ProvableZdr.Gate.Proof.Sub.Pid1Entries.RequestOpen
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.RequestExitRows
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.WeightsBranchResults

namespace ProvableZdr.Gate.Proof.Pid1Entries.Request
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs X86 X86Proofs Census CallSetup Sub.Kept

set_option maxRecDepth 100000

theorem afterOpen {r : Row} (anchors : r.anchors = []) (returns : r.returns = [.at 0x401256 chain])
    (quiet : Coverage.syscallRows.all (fun row => !((r.live ++ r.anchors).any
      (fun p => decide (p.lo ≤ row.1) && decide (row.1 ≤ p.hi)))) = true)
    {h s w} (inv : Invariant installed h s w) (sel : Control.selected s) (holds : r.Holds h s)
    (on : ∃ p ∈ r.live, onSpan h (ThreadContext.capture s) p) :
    Failed h ∨ ∃ t, (∀ g ∈ r.regs, s.regValue g = t.regValue g) ∧
      (∀ a, r.Q a → Control.gateByte s a = Control.gateByte t a) ∧ success t ∧
      t.regValue .r14 = 0x4510c8 ∧ ((t.regValue .r13).setWidth 32 = 6 → bytesAt t 0x4510c8 "END".toUTF8) := by
  obtain ⟨h0,e0,_,rest,i,split,src,dec,active,anch,regs,bytes,stay,_⟩ := holds _ (here_capture sel) on
  rcases anch with ⟨_, p, mem, _⟩ | ⟨p, mem, pre, call, tail, im, ret, _, cc, stack, pos, live, rip⟩
  · simp [anchors] at mem
  rw [returns] at mem
  obtain rfl := List.mem_singleton.mp mem
  have callPc := (rip_of_on pos).1
  have table : ∀ row ∈ ReleasePC.cryptoCalls, row.1 = 0x401256 → row.2.2 = 0x40125b := by decide +kernel
  obtain rfl : ret = 0x40125b := table _ cc.call callPc
  have chainH : 0x401256 :: chain <+: callSites h0 := by
    rw [callSites_of stack]
    apply List.cons_prefix_cons.mpr
    exact ⟨callPc.symm, pos.2.2⟩
  obtain ⟨_, next⟩ := inv_after' (split ▸ inv)
  have eEq : e0 = ⟨e0.before,.run i,e0.after,e0.events⟩ := by cases e0; simp only at dec ⊢; rw [dec]
  have decision := decisionAtReturn src live active.1 (Phase.anchor_step inv split dec)
    (by rw [rip]; rfl) chainH (eEq ▸ next)
  rw [← eEq] at decision
  rcases decision with ⟨nx,fail⟩ | good
  · left
    refine ⟨nx, ?_⟩
    rw [split, ← List.singleton_append, ← List.append_assoc]
    exact Sub.SealSite.quiet_stretch _ fail (fun y hy =>
      since_quiet quiet (split ▸ inv) dec stay y (List.mem_cons_of_mem _ hy))
  · exact .inr ⟨_, regs, bytes, good⟩

private theorem testFlagsAt {h s w} (inv : Invariant installed h s w) (sel : Control.selected s)
    (pc : s.RIP = 0x40125d) : condHolds 4 (StatusFlags.ofRFLAGS s.RFLAGS) = ((s.regValue .rax).setWidth 32 == 0) := by
  have seen : (testFlags ((s.regValue .rax).setWidth 32)).Allows (StatusFlags.ofRFLAGS s.RFLAGS) := by
    apply (privconst% ProvableZdr.Gate.Proof.Sub.Pid1Entries.WeightsBranchResults ProvableZdr.Gate.Proof.Pid1Entries.Weights.testAt)
      (BitVec.setWidth 32) inv sel 0x40125b _ pc (by unfold ProtectedInterior; decide +kernel) (by decide) (by decide)
    intro h' t v i u es src active ip step
    obtain ⟨eff,ext⟩ := plain F4011a0P00.row40125b src.endpoint.refined.machine active ip step (fun _ => rfl)
    refine ⟨Receive.selected_of_tables active (by unfold CryptoBridge.KernelTables; rw [ext]),
      RegRows.R4011a0P00.reg40125b src active (congrArg BitVec.toNat ip) step .rax (by decide), ?_⟩
    have fl : (testFlags (((t.regValue .rax).setWidth 32) &&& ((t.regValue .rax).setWidth 32))).Allows _ := eff.flags
    simpa only [BitVec.and_self] using fl
  exact seen.2.2.2.1

theorem wipeFailure {h s w} (inv : Invariant installed h s w) (sel : Control.selected s)
    (pc : s.RIP = 0x4012a8) (caller : chain <+: callSites h) : Failed h := by
  have on : ∃ p ∈ openWipe.live, onSpan h (ThreadContext.capture s) p :=
    ⟨_, List.mem_singleton_self _, by change _ ≤ s.RIP.toNat; rw [pc]; decide,
      by change s.RIP.toNat ≤ _; rw [pc]; decide, caller⟩
  obtain ⟨h0,e,_,rest,i,split,src,dec,active,anch,_,_,stay,_⟩ :=
    Row.holds_regs openWipe openWipe_closed (by simp [openWipe]) rfl
      (by simp [openWipe]) inv _ (here_capture sel) on
  rcases anch with ⟨_,p,mem,pos⟩ | ⟨_,bad,_⟩
  · obtain rfl := List.mem_singleton.mp mem
    have ip : e.before.RIP = 0x40125d := BitVec.eq_of_toNat_eq (rip_of_on pos).1
    have on0 : ∃ p ∈ openStatus.live, onSpan h0 (ThreadContext.capture e.before) p :=
      ⟨_, List.mem_singleton_self _, by change _ ≤ e.before.RIP.toNat; rw [ip]; decide,
        by change e.before.RIP.toNat ≤ _; rw [ip]; decide, pos.2.2⟩
    rcases afterOpen (r := openStatus) rfl rfl (by decide +kernel) src active
        (Row.holds_regs _ openStatus_closed (by simp [openStatus]) rfl (by simp [openStatus]) src) on0 with
      failed | ⟨t, regs, _, success0, _⟩
    · obtain ⟨nx, sent⟩ := failed
      refine ⟨nx, ?_⟩
      rw [split]
      exact Sub.SealSite.quiet_stretch _ sent (since_quiet (r := openWipe) (by decide +kernel)
        (split ▸ inv) dec stay)
    · obtain ⟨_,_,_,dest⟩ := Sub.MTruncate.jcc32_exec (p := 0x40125d) (cc := 4) (d := 0x1e7d)
        (T := 0x4030e0) (F := 0x401263) src.endpoint.refined.machine active ip (by decide) (by decide)
        (by decide) (by decide +kernel) (by decide) (by decide) (Phase.anchor_step inv split dec)
      have ok : condHolds 4 (StatusFlags.ofRFLAGS e.before.RFLAGS) = true := by
        rw [testFlagsAt src active ip, regs .rax (by decide), show (t.regValue .rax).setWidth 32 = 0 from success0]; rfl
      rw [ok] at dest
      have reached : e.after.RIP = 0x4030e0 := dest
      have activeU := (F4011a0P00.step40125d src active ip (Phase.anchor_step inv split dec)).1
      obtain ⟨_,p,mem,onU⟩ := after_anchor_on inv (here_capture sel) on split stay (selected_of_runRow activeU active)
        (by rw [reached]; decide)
      exact (not_on_of_all (pc := 0x4030e0) (L := openWipe.live ++ openWipe.anchors) (by decide)
        (congrArg BitVec.toNat reached) ⟨p,mem,onU⟩).elim
  · simp [openWipe] at bad

end ProvableZdr.Gate.Proof.Pid1Entries.Request
