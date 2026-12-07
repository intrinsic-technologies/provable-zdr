import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.ScanRegion
import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.PipeClosingRun
import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.InputConfinement

/-! # Where PID 1 can be while a particular allocated pipe end is still open -/

namespace ProvableZdr.Gate.Proof.Sub.Pid1FdSources.PipeLifetime
open Spec Spec.Gate LinuxUser LinuxUser.Machine CallSetup Sub.Kept Sub.Pid1OpenSites

set_option maxRecDepth 100000
set_option maxHeartbeats 3000000

def Live (which : Launch.Pipe2Which) (writer : Bool) (fd : Nat) (h : List Edge) (s : KernelState) : Prop :=
  ((region which writer).State h s ∧ WordAt s (wordAddr which writer) fd) ∨
  (Scan.region.State h s ∧ WordAt s (wordAddr which writer) fd) ∨ PipeClosing.State fd s

private theorem left_region (bss : BssFdStepSrc) {h s w i u es which writer}
    (inv : Invariant installed h s w) (src : SourceFacts h s) (on : Control.selected s)
    (step : Engine.step P s (.run i) = .next u es) (active : Activated h) (unwiped : s.RIP ≠ 0x4000a7)
    (edge : (s.RIP.toNat,u.RIP.toNat) ∈ (region which writer).exits) :
    u.RIP.toNat ∈ Scan.Program.entries ∨ ∃ f : Fixed, u.RIP.toNat = f.close.reset ∧ wordIndex which writer = f.index := by
  have exits : (region which writer).exits.all (fun t => Scan.Program.entries.contains t.2 ||
      Fixed.all.any (fun f => t.2 == f.close.reset && wordIndex which writer == f.index) ||
      t == (0x4037b3,0x404444) || t == (0x40060e,0x4008c9) || t.1 == 0x4000a7) = true := by
    cases which <;> cases writer <;> decide +kernel
  have cases_ := List.all_eq_true.mp exits _ edge
  simp only [Bool.or_eq_true,Bool.and_eq_true,List.contains_iff_mem,List.any_eq_true,beq_iff_eq] at cases_
  rcases cases_ with (((enter | ⟨f,_,matched⟩) | fork) | early) | wipe
  · exact .inl enter
  · exact .inr ⟨f,matched⟩
  · have ip := InputPath.fork_je_parent inv src on (BitVec.eq_of_toNat_eq (Prod.mk.inj fork).1) step
    exact absurd ((congrArg BitVec.toNat ip).symm.trans (Prod.mk.inj fork).2) (by decide)
  · have ip := (privconst% ProvableZdr.Gate.Proof.Sub.Pid1FdSources.CleanupModelWord
      ProvableZdr.Gate.Proof.Sub.Pid1FdSources.ModelOpen.active_fall) bss inv src on
      (BitVec.eq_of_toNat_eq (Prod.mk.inj early).1) step active
    exact absurd ((congrArg BitVec.toNat ip.2).symm.trans (Prod.mk.inj early).2) (by decide)
  · exact (unwiped (BitVec.eq_of_toNat_eq wipe)).elim

theorem confined_of_agreement (agree : SourceAgreement) (bss : BssFdStepSrc) {h s w fd}
    (inv : Invariant installed h s w) (src : SourceFacts h s) (unwiped : ¬ Sub.MTruncate.Wiped h)
    (live : ¬ ModelOpen.NoPipeAt (pid1FdLedger h) fd) :
    ∃ which writer, fd ≤ 7 ∧ Live which writer fd h s := by
  obtain ⟨pre,e,tail,which,writer,cut,installedFd,unclosed⟩ := origin_of_agreement agree inv src live
  obtain ⟨_,after,afterSrc⟩ := (privconst% ProvableZdr.Gate.Proof.Sub.Pid1FdSources.PipeReturn
      ProvableZdr.Gate.Proof.Sub.Pid1FdSources.source_after) inv src cut
  obtain ⟨_,prior⟩ := inv_at inv cut
  obtain ⟨a,call,dec,pending,num,buf,chain,zero,lo,hi,word⟩ := installedFd
  have init : (region which writer).State (pre ++ [e]) e.after ∧ Activated pre := by
    obtain ⟨t,d,u,es⟩ := e
    change d = .reply a at dec
    subst d
    exact start prior (src_at src cut) after afterSrc.machine (step_at inv cut)
      ⟨a,call,rfl,pending,num,buf,chain,zero,lo,hi,word⟩
  refine ⟨which,writer,hi,?_⟩
  apply after_anchor (C := Live which writer fd) inv cut (.inl ⟨init.1,word⟩)
  intro pr x rest split old
  have atX : h = (pre ++ e :: pr) ++ x :: rest := by rw [cut,split]; simp
  obtain ⟨_,ix⟩ := inv_at inv atX
  have sx := src_at src atX
  obtain ⟨_,iu,su⟩ := (privconst% ProvableZdr.Gate.Proof.Sub.Pid1FdSources.PipeReturn
      ProvableZdr.Gate.Proof.Sub.Pid1FdSources.source_after) inv src atX
  have ran := step_at inv atX
  have exclude := unclosed x (by simp [split])
  have noWipe (i) (d : x.decision = .run i) (on : Control.selected x.before) (ip : x.before.RIP = 0x4000a7) : False :=
    unwiped ⟨x,by simp [atX],⟨i,d⟩,on,ip⟩
  obtain ⟨t,d,u,es⟩ := x
  rcases old with ⟨path,value⟩ | ⟨scan,value⟩ | closing
  · have saved := word_keep bss ix sx path ran iu.endpoint.refined.machine noWipe value
    rcases ControlRegion.step (checked which writer) ix sx path ran with inside | ⟨⟨i,decision⟩,on,onU,cross⟩
    · exact .inl ⟨inside,saved⟩
    · change d = .run i at decision
      subst d
      obtain ⟨y,m,act⟩ := init.2
      have activated : Activated (pre ++ e :: pr) := ⟨y,List.mem_append_left _ m,act⟩
      rcases left_region bss ix sx on ran activated (noWipe i rfl on) cross with enter | ⟨f,atReset,index⟩
      · exact .inr (.inl ⟨Scan.start onU enter,saved⟩)
      · have addr := f.at_reset iu su onU atReset
        have same : (f.close.address u).toNat = wordAddr which writer :=
          addr.trans (by rw [wordAddr_index,index])
        exact .inr (.inr (PipeClosing.at_reset bss f.close iu su onU atReset (by cases f <;> decide) hi (same ▸ saved)))
  · rcases Scan.keep_or_close bss ix sx scan ran iu.endpoint.refined.machine hi value with stays | ⟨i,rfl,on,close⟩
    · exact .inr (.inl stays)
    · exact .inr (.inr (PipeClosing.run hi ix on close ran))
  · right; right
    by_cases own : ∃ i, d = .run i ∧ Control.selected t
    · obtain ⟨i,rfl,on⟩ := own
      exact PipeClosing.run hi ix on closing ran
    · exact PipeClosing.idle hi ix sx closing ran (fun i dec on => own ⟨i,dec,on⟩) exclude

end ProvableZdr.Gate.Proof.Sub.Pid1FdSources.PipeLifetime
