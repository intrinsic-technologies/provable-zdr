import ProvableZdr.Gate.Proof.Sub.HandlerWalks.PreparePipe
import ProvableZdr.Gate.Proof.Sub.HandlerWalks.PipeAlloc
import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.PreparedPair
import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.FdCalls
import ProvableZdr.Gate.Proof.Machine.HistoryInduction

namespace ProvableZdr.Gate.Proof.Sub.ChildExec
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs

/-- The three measured pipe2 callers return the read end of the freshly
allocated pipe. The other handler result is negative and records no pipe. -/
theorem allocationId {h w} {e : Edge} {c : Call} {pipe : PipeId}
    (inv : Invariant installed h e.before w) (src : SourceFacts h e.before)
    (target : MachineInv e.after) (step : Engine.step P e.before e.decision = .next e.after e.events)
    (seen : e.call = some c) (who : c.tid = pid1) (nr : c.nr = 293)
    (made : createdPipe e c = some pipe) : pipe = e.before.external.freshPipe := by
  obtain ⟨s,d,u,es⟩ := e
  obtain ⟨tid,n,args,result⟩ := c
  dsimp only at who nr
  subst tid n
  rcases Contracts.Attempt.call_cases seen with ⟨answers,dec,_⟩ | ⟨answers,dec⟩
  · change d = .reply answers at dec
    subst d
    obtain ⟨call,_,number,_,_⟩ := Contracts.Attempt.call_reply rfl seen
    have num : Engine.syscallNumber call.entry.context = 293 := BitVec.eq_of_toNat_eq number.symm
    obtain ⟨_,which,_,pending,_⟩ := Sub.Pid1FdSources.PipeSlots.pending_allocation inv src call num
    obtain ⟨c,v,record,_,_,_,ret,_,_,_,failed | ⟨_,new,_⟩⟩ :=
      Sub.HandlerWalks.prepare_pipe_frame inv src.machine target which pending step
    · cases Option.some.inj (seen.symm.trans record)
      have nz : v ≠ 0 := Int.ne_of_lt failed
      change result = some v at ret
      subst result
      simp [createdPipe,nz,guard] at made
      cases made
    · cases Option.some.inj (seen.symm.trans record)
      exact Option.some.inj (made.symm.trans new)
  · obtain ⟨actor,task,entry,wait,found,blocked,number,_,_⟩ := Contracts.Attempt.call_resume dec seen
    rw [← actor] at found
    exact ((Sub.Pid1FdSources.fdCallsAt inv src).notBlocked _ _ _ found blocked (by rw [← number]; exact (by decide : 293 ∈ ([2,3,41,293] : List Nat)))).elim

theorem allocationFresh {h w} {e : Edge} {c : Call} {pipe : PipeId}
    (inv : Invariant installed h e.before w) (src : SourceFacts h e.before)
    (target : MachineInv e.after) (step : Engine.step P e.before e.decision = .next e.after e.events)
    (seen : e.call = some c) (who : c.tid = pid1) (nr : c.nr = 293) (made : createdPipe e c = some pipe) :
    e.before.external.pipes.contains pipe = false := by
  rw [allocationId inv src target step seen who nr made]
  exact Sub.HandlerWalks.fresh_pipe_absent _

end ProvableZdr.Gate.Proof.Sub.ChildExec
