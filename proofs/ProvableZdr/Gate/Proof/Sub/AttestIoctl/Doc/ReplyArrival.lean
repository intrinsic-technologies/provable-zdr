import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.ReplyStatement
import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.Back
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.SiteCaller
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.ReadEdgeCore
import ProvableZdr.Gate.Contracts.CallSetup.PendingFrame

namespace ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs CallSetup
open Sub.Pid1FdSources Sub.Kept

/-- The accepted ioctl edge that installed the context still visible at the wrapper RET. -/
structure ReplyArrival (h : List Edge) (s : KernelState) (pre : List Edge) (e : Edge)
    (tail : List Edge) (w : Cursor) (c : Call) : Prop where
  split : h = pre ++ e :: tail
  prior : Invariant installed pre e.before w
  source : SourceFacts pre e.before
  step : Engine.step P e.before e.decision = .next e.after e.events
  reply : ∃ answers, e.decision = .reply answers
  call : e.call = some c
  pid : c.tid = pid1
  ioctl : c.nr = 16
  zero : c.result = some 0
  stack : (0x402efc :: ch) <+: callSites pre
  shown : Control.scrubContext e.after = some (ThreadContext.capture s)
  idle : Unmoved (ThreadContext.capture s) tail

theorem ReplyArrival.quiet {h s pre e tail w c} (ret : ReplyArrival h s pre e tail w c) :
    ∀ y ∈ tail, Sub.SealSite.QuietEdge y := by
  intro y mem c call pid
  obtain ⟨task,entry,found,carries,_⟩ := Pid1Entries.carried_of_call call pid
  exact (not_carries_of_shown (ret.idle y mem).1 found carries).elim

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem replyArrival {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (selected : Control.selected s) (pc : s.RIP.toNat = 0x4000f8)
    (chain : (0x402efc :: ch) <+: callSites h) (zero : s.regValue .rax = 0) :
    ∃ pre e tail v c, ReplyArrival h s pre e tail v c := by
  obtain ⟨pre,e,tail,t,entry,val,split,notOwn,found,carries,cap,shown,idle⟩ :=
    setter_return inv src selected (by rw [pc]; decide +kernel)
  obtain ⟨w',prior⟩ := inv_at inv split
  have earlier := src_at src split
  have step := step_at inv split
  obtain ⟨row,back⟩ := complete_row earlier.machine found carries val
  have ip : (Pid1Prov.savedIssueContext entry).RIP.toNat = 0x4000f6 := by
    have two : (Pid1Prov.savedIssueContext entry).RIP.toNat + 2 = s.RIP.toNat := by
      rw [← back, ← cap]; rfl
    omega
  rw [ip] at row
  have num : (Engine.syscallNumber entry.context).toNat = 16 := row_number row (by decide +kernel)
  have nr : Engine.syscallNumber entry.context = 16 := BitVec.toNat_inj.mp num
  have saved : t.phase = .syscall entry ∨ ∃ wait, t.phase = .blocked entry wait := by
    rcases carries with ph | ⟨wait,ph⟩ | ⟨code,ph⟩
    · exact .inl ph
    · exact .inr ⟨wait,ph⟩
    · exact (earlier.machine.pid1Ctx.not_interrupted found ph).elim
  obtain ⟨cur,phase⟩ := earlier.machine.ioctlPending found nr saved
  obtain ⟨p,pending,_,same⟩ := pendingSyscall?_of cur found phase
  have chains : callSites h = callSites pre := split ▸ callSites_quiet
    (fun y hit => by rcases List.mem_cons.mp hit with rfl | m; exact notOwn; exact (idle y m).2)
  have reply : ∃ ans, e.decision = .reply ans := by
    apply Classical.byContradiction
    intro other
    obtain ⟨_,found',_⟩ := pending_nonreply_frame cur found phase (fun a d => other ⟨a,d⟩) step
    exact not_carries_of_shown shown found' (.inl phase)
  obtain ⟨ans,dec⟩ := reply
  have actual : ∃ c, e.call = some c ∧ c.tid = pid1 ∧ c.nr = 16 := by
    simp [Edge.call,dec,cur,pending,same,num]
  obtain ⟨c,call,pid,ioctl⟩ := actual
  have result := Pid1Entries.result_of_visible call pid shown
  change c.result = some (s.regValue .rax).toInt at result
  exact ⟨pre,e,tail,w',c,split,prior,earlier,step,⟨ans,dec⟩,call,pid,ioctl,
    by rw [result,zero]; decide,chains ▸ chain,shown,idle⟩

end ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc
