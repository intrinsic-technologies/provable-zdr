import ProvableZdr.Gate.Proof.Machine.Quiet.RestBeforeWait
import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.WaitArgument
import ProvableZdr.Gate.Proof.Sub.MTruncate.WaitResult

namespace ProvableZdr.Gate.Proof.QuietRest.WaitAfter
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs CallSetup Census Census.Prov
open Sub.ChildReadEnds Sub.Kept Sub.MTruncate

/-- A first failed wait returns at the RET of one of the two measured callers.
On the normal collect path its negative result differs from the saved child PID. -/
theorem firstReturn {h s w d u es c n tid ctx} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (live : Live h tid) (step : Engine.step P s d = .next u es)
    (call : (Edge.mk s d u es).call = some c) (who : c.tid = pid1) (nr : c.nr = 61)
    (result : c.result = some n) (negative : n < 0) (arg : c.args.arg1 = BitVec.ofNat 64 tid.val)
    (here : Here u ctx) :
    ctx.RIP.toNat = 0x400272 ∧
      (([0x403895] <+: callSites (h ++ [⟨s,d,u,es⟩]) ∧ ctx.get .rax ≠ ctx.get .r13) ∨
       [0x400446,0x4057d6] <+: callSites (h ++ [⟨s,d,u,es⟩])) := by
  obtain ⟨t,en,found,carries,num,args,value⟩ := pid1_record_entry call who
  have inactive : ¬Control.selected s := fun sel =>
    scrub_not_carries (Control.activeContext sel.1 sel.2) found carries
  obtain ⟨frame, keep⟩ := nonPid1Frame_step Sub.Pid1Stack.handlers inv src.machine step (fun _ _ => inactive)
  have sites : callSites (h ++ [⟨s,d,u,es⟩]) = callSites h := by
    apply callSites_of
    rw [callStack_snoc, keep]
    rfl
  rw [sites]
  have result' : (Contracts.Attempt.callValue u pid1).map BitVec.toInt = some n := value.symm.trans result
  rcases here with shown | ⟨t',e',row,held,rfl⟩
  · rcases frame.visible ctx shown with old | ⟨task,entry,v,row,held,rfl⟩
    · exact (scrub_not_carries old found carries).elim
    cases Option.some.inj (found.symm.trans row)
    obtain rfl := carries_unique held carries
    obtain ⟨pc,ip,regs,_⟩ := Sub.Pid1Stack.measured_of_carries src.machine row held
    have recNr : (Engine.syscallNumber entry.context).toNat = 61 := num.symm.trans nr
    have census : ∀ p ∈ Coverage.syscallRows, p.2 = 61 → p.1 = 0x400270 := by decide
    have addr : pc = (0x400270 : BitVec 64) := BitVec.eq_of_toNat_eq (census _ regs.row recNr)
    have issue : (Pid1Prov.savedIssueContext entry).RIP.toNat = 0x400270 := by
      change (entry.returnPoint.rip - 2).toNat = _
      rw [ip,addr]; rfl
    refine ⟨by rw [Census.syscallComplete_rip,ip,addr]; rfl, ?_⟩
    have before : Here s (Pid1Prov.savedIssueContext entry) := .inr ⟨_,_,row,held,rfl⟩
    obtain ⟨p, mem, lo, hi, chain⟩ := region_before_failed_wait inv src live _ before
    have cases_ : ∀ p ∈ forkWaitSpans, p.lo ≤ 0x400270 → 0x400270 ≤ p.hi →
        p.chain = [0x403895] ∨ p.chain = [0x400446,0x4057d6] := by decide
    rw [issue] at lo hi
    rcases cases_ p mem lo hi with normal | cleanup
    · rw [normal] at chain
      refine .inl ⟨chain,?_⟩
      have same := argument_eq_r13 inv src before issue chain
      have pid : (Pid1Prov.savedIssueContext entry).get .rdi = BitVec.ofNat 64 tid.val := by
        rw [args] at arg
        exact arg
      have r13 := (complete_regs entry v .r13 (by decide)).trans (same.symm.trans pid)
      rw [scrub_callValue shown] at result'
      have sign : ((entry.complete v).get .rax).toInt = n := Option.some.inj result'
      obtain ⟨_,small,_⟩ := ChildFds.engine_fork_origin inv live.1
      intro eq
      rw [eq,r13,tid_toInt small] at sign
      rw [← sign] at negative
      exact (Int.not_lt_of_ge (show 0 ≤ Int.ofNat tid.val from Int.natCast_nonneg _)) negative
    · exact .inr (cleanup ▸ chain)
  · obtain ⟨v,hv,_⟩ := Option.map_eq_some_iff.mp result'
    exact (value_not_carries hv row held).elim

end ProvableZdr.Gate.Proof.QuietRest.WaitAfter
