import ProvableZdr.Gate.Proof.Sub.ChildSetup.ForkPipeReturn
import ProvableZdr.Gate.Proof.Sub.ChildSetup.ForkPrepRow
import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.PipeSequence
import ProvableZdr.Gate.Proof.Pid1Prov.PrepRegion

namespace ProvableZdr.Gate.Proof.Sub.ChildSetup
open Spec Spec.Gate LinuxUser LinuxUser.Machine CallSetup Census Pid1Prov Sub.Kept Pid1FdSources PipeSlots

private def pipeTest (which : Launch.Pipe2Which) : Row where
  anchors := [Span.at 0x400117 [pipeCaller which]]
  live := [⟨which.retPC.toNat,pipeFall which,[]⟩]
  regs := [.rax]

/-- The actual successful allocation before a fall-through from the signed result test.
Until the fall-through the exact pipe descriptions, queues and attempt are retained. -/
theorem pipeReply_at_fall {h s w} (which : Launch.Pipe2Which)
    (inv : Invariant installed h s w) (src : SourceFacts h s)
    (on : Control.selected s) (pc : s.RIP.toNat = pipeFall which) :
    ∃ pre e tail a f, h = pre ++ e :: tail ∧ (callStack pre).head? = some f ∧
      f.continuation = which.retPC ∧ e.decision = .reply a ∧
      Launch.PendingPipe2 which.fildes which.retPC e.before ∧ e.after.regValue .rax = 0 ∧
      PrepKeeps (pre ++ [e]) h e.after s := by
  have live : ∃ p ∈ (pipeTest which).live, onSpan h (ThreadContext.capture s) p := by
    refine ⟨_,List.mem_singleton_self _,?_,?_,List.nil_prefix⟩
    · change which.retPC.toNat ≤ s.RIP.toNat
      rw [pc]; cases which <;> decide
    · exact Nat.le_of_eq pc
  have closed : (pipeTest which).closed = true := by cases which <;> decide +kernel
  obtain ⟨g,anchor,v,rest,j,split,prior,dec,sel,pos,regs,_,stay,_⟩ :=
    (pipeTest which).holds_regs_src closed (fun _ no => by cases no) rfl (fun _ no => by cases no)
      inv src _ (here_capture on) live
  rcases pos with ⟨_,p,mem,lo,hi,chain⟩ | ⟨_,bad,_⟩
  · obtain rfl := List.mem_singleton.mp mem
    have ip : anchor.before.RIP = 0x400117 := BitVec.eq_of_toNat_eq (Nat.le_antisymm hi lo)
    obtain ⟨f,head,cont⟩ := pipeHead_of_chain which prior chain
    have earlier := src_prefix src split
    have stage := stage_afterPrepSpill (prepInv_of_source prior earlier)
      (.inl ⟨f,List.mem_of_head? head,by rw [cont]; cases which <;> decide⟩)
    have keep := prepKeeps_from_anchor (r := pipeTest which) inv src split sel
      ⟨_,List.mem_singleton_self _,lo,hi,chain⟩ stay (here_capture on) live stage
      (.inl (by cases which <;> decide +kernel)) (by cases which <;> decide +kernel)
    obtain ⟨pre,e,tail,a,cut,top,reply,pend,rax,retains⟩ :=
      pipeReply_at_ret which prior earlier head cont sel ip
    have raxEq : s.regValue .rax = e.after.regValue .rax :=
      ((regs .rax (List.mem_singleton_self _)).trans (reg_kept (pc := 0x400117) (reg := .rax)
        (by decide +kernel) prior sel (congrArg BitVec.toNat ip) (PhaseSrc.anchor_step inv split dec))).trans rax
    obtain ⟨_,before⟩ := inv_at prior cut
    obtain ⟨_,after,next⟩ := (privconst% ProvableZdr.Gate.Proof.Sub.Pid1FdSources.PipeReturn
      ProvableZdr.Gate.Proof.Sub.Pid1FdSources.source_after) prior earlier cut
    have ran := step_at prior cut
    have nonneg := pipeFall_nonnegative which inv src on pc
    rcases e with ⟨t,d,u,es⟩
    change d = .reply a at reply
    subst d
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,outcome⟩ :=
      Launch.pipe2_reply_step before (src_at earlier cut).machine after next.machine which.fildes_cases pend ran
    have ok := outcome.resolve_left (fun bad => Bool.noConfusion ((raxEq ▸ nonneg).symm.trans bad.1))
    exact ⟨pre,_,tail ++ anchor :: rest,a,f,by simp [split,cut],top,cont,rfl,pend,ok.1,retains.trans keep⟩
  · cases bad

end ProvableZdr.Gate.Proof.Sub.ChildSetup
