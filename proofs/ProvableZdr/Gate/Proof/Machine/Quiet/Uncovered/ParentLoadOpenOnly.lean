import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.ParentLoadSyscallRow
import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.ParentLoadSwitch

namespace ProvableZdr.Gate.Proof.QuietRest.ParentWire.Chunk
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs X86 X86Proofs CallSetup Census Sub.Kept

set_option maxRecDepth 65536
set_option maxHeartbeats 2000000

private abbrev chain : List Nat := [0x400020,0x400fce]

private theorem guard_false {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (pc : s.RIP = 0x4011ba) (under : chain <+: callSites h) :
    condHolds 7 (StatusFlags.ofRFLAGS s.RFLAGS) = false := by
  have value := load_index inv (parts_of_src src) (past_of_src src) sel (by rw [pc]; decide) under
  obtain ⟨_,e,_,_,inv0,_,on,num,step,cap⟩ := (privconst% ProvableZdr.Gate.Proof.Sub.Pid1Entries.ModelWriteChild
    ProvableZdr.Gate.Proof.Pid1Entries.ModelFile.previous) (q := 0x4011b7) inv src sel (congrArg BitVec.toNat pc)
      (by decide +kernel) (by decide)
  have ip : e.before.RIP = 0x4011b7 := BitVec.eq_of_toNat_eq num
  have eq : s.regValue .rax = e.after.regValue .rax := congrArg (fun c => c.get .rax) cap
  rw [eq,(dispatcher_cmp_effect inv0.endpoint.refined.machine on ip step).2.1] at value
  have eff := (F4011a0P00.row4011b7.step inv0.endpoint.refined.machine on ip step).1
  have cf : (StatusFlags.ofRFLAGS e.after.RFLAGS).CF = (cmpSpec ((e.before.regValue .rax).setWidth 32) 5).CF := eff.flags.1
  have zf : (StatusFlags.ofRFLAGS e.after.RFLAGS).ZF = (cmpSpec ((e.before.regValue .rax).setWidth 32) 5).ZF := eff.flags.2.2.2.1
  rw [show s.RFLAGS = e.after.RFLAGS from congrArg Machine.ThreadContext.RFLAGS cap,condHolds_7,cf,zf,value]; decide

private def guardRow : Row where
  anchors := [.at 0x4011ba chain]
  live := [.at 0x4012ad chain]

private theorem no_default {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (pc : s.RIP = 0x4012ad) (under : chain <+: callSites h) : False := by
  have here := here_capture sel
  have pos : ∃ p ∈ guardRow.live, onSpan h (Machine.ThreadContext.capture s) p :=
    ⟨.at 0x4012ad chain,by decide,by change 0x4012ad ≤ s.RIP.toNat; rw [pc]; decide,
      by change s.RIP.toNat ≤ 0x4012ad; rw [pc]; decide,under⟩
  obtain ⟨pre,e,_,tail,i,cut,prior,dec,on,anchor,_,_,stay,_⟩ := Row.holds_regs_src guardRow (by kept_closed guardRow)
    (by simp [guardRow]) rfl (by simp [guardRow]) inv src _ here pos
  rcases anchor with ⟨_,a,member,lo,hi,stack⟩ | ⟨_,bad,_⟩
  · obtain rfl := List.mem_singleton.mp member
    have ip : e.before.RIP = 0x4011ba := BitVec.eq_of_toNat_eq (Nat.le_antisymm hi lo)
    have flag := guard_false prior (src_prefix src cut) on ip stack
    obtain ⟨_,ext,_,dest⟩ := Receive.jumpForm_step_exact (.jcc32 7 0xed) prior.endpoint.refined.machine on
      (by rw [ip]; decide) (by rw [ip]; decide) (by rw [ip]; decide +kernel) (PhaseSrc.anchor_step inv cut dec)
    have next : e.after.RIP = 0x4011c0 := by rw [dest,flag,ip]; decide
    have numeric : e.after.RIP.toNat = 0x4011c0 := congrArg BitVec.toNat next
    have after := Receive.selected_of_tables on (by unfold CryptoBridge.KernelTables; rw [ext])
    obtain ⟨g,p,mem,live⟩ := after_anchor_on inv here pos cut stay after (by rw [numeric]; decide +kernel)
    exact not_on_of_all (L := guardRow.live ++ guardRow.anchors) (pc := 0x4011c0) (by decide)
      (by change e.after.RIP.toNat = _; exact numeric) ⟨p,mem,live⟩
  · simp [guardRow] at bad

/-- The LOAD caller cannot reach the dispatch arms for any other syscall,
whether its measured context is running, parked or already saved in a syscall. -/
theorem only_create {h s w task entry} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (found : s.external.task? pid1 = some task) (held : Coverage.Carries task.phase entry)
    {p : Span} (member : p ∈ scrubRow.live ++ scrubRow.anchors) (onSpan' : onSpan h (Pid1Prov.savedIssueContext entry) p) :
    (Pid1Prov.savedIssueContext entry).RIP.toNat = 0x4003c6 := by
  rcases open_or_other src.machine found held member onSpan' with ip | other
  · exact ip
  exfalso
  have here : Here s (Pid1Prov.savedIssueContext entry) := .inr ⟨_,_,found,held,rfl⟩
  obtain ⟨pre,e,_,tail,i,cut,prior,dec,on,anchor,_,_,stay,_⟩ := Row.holds_regs_src otherCalls otherCalls_closed
    (by simp [otherCalls]) rfl (by simp [otherCalls]) inv src _ here other
  rcases anchor with ⟨_,a,mem,lo,hi,stack⟩ | ⟨_,bad,_⟩
  · simp only [otherCalls,List.mem_cons,List.mem_nil_iff,or_false] at mem
    rcases mem with rfl | rfl
    · have ip : e.before.RIP = 0x4011c0 := BitVec.eq_of_toNat_eq (Nat.le_antisymm hi lo)
      have earlier := src_prefix src cut
      have idx := load_index prior (parts_of_src earlier) (past_of_src earlier) on (by rw [ip]; decide) stack
      have step := PhaseSrc.anchor_step inv cut dec
      have target := (dispatcher_jump_row prior on ip ⟨3,by decide⟩ (by rw [idx]; rfl) step).1
      have numeric : e.after.RIP.toNat = 0x401dc5 := target.trans (by decide +kernel)
      have after := Receive.selected_of_tables on (dispatcher_jump_frame prior.endpoint.refined.machine on ip step).1
      obtain ⟨g,q,hm,atQ⟩ := after_anchor_on inv here other cut stay after (by rw [numeric]; decide +kernel)
      exact not_on_of_all (L := otherCalls.live ++ otherCalls.anchors) (pc := 0x401dc5) (by decide +kernel)
        (by change e.after.RIP.toNat = _; exact numeric) ⟨q,hm,atQ⟩
    · exact no_default prior (src_prefix src cut) on (BitVec.eq_of_toNat_eq (Nat.le_antisymm hi lo)) stack
  · simp [otherCalls] at bad

end ProvableZdr.Gate.Proof.QuietRest.ParentWire.Chunk
