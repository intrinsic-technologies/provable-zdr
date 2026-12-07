import ProvableZdr.Gate.Contracts.Cleanup.FlagBranch
import ProvableZdr.Gate.Contracts.Cleanup.History
import ProvableZdr.Gate.Contracts.Cleanup.ParentForkResult
import ProvableZdr.Gate.Contracts.Launch.ForkReturn

namespace ProvableZdr.Gate.Proof.Cleanup
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86.UserProcess X86Proofs

/-- In a measured parent return, the value tested by TEST is the signed result
observed on the very same history's fork reply. The RET reads the saved
continuation after any intervening turns that preserve PID 1’s saved registers. -/
theorem reached_parent_fork_return_value {h p resumed middle ret s w answers es i retEvents}
    (inv : Invariant installed (((h ++ [⟨p,.reply answers,resumed,es⟩]) ++ middle) ++ [⟨ret,.run i,s,retEvents⟩]) s w)
    {call : KernelData.PendingSyscall p.external pid1} (pending : p.external.pendingSyscall? pid1 = some call)
    (nr : Engine.syscallNumber call.entry.context = 57)
    (peers : ∀ e ∈ middle, Control.scrubContext e.after = Control.scrubContext e.before)
    (active : Control.selected ret) (atRet : ret.RIP = 0x400216)
    (read : Readable ret.external (stackPtr ret) 8) (saved : memLoad ret.external (stackPtr ret) 64 = 0x4037aa) :
    s.RIP = 0x4037aa ∧ retEvents = [] ∧ ∃ n : Int,
      (Edge.mk p (.reply answers) resumed es).call =
        some ⟨pid1,57,Engine.syscallArguments call.entry.context,some n⟩ ∧
      (s.regValue .rax).toInt = n ∧ (n < 0 ∨ (1 < n ∧ n < pidMaxLimit)) := by
  let reply := Edge.mk p (.reply answers) resumed es
  let back := Edge.mk ret (.run i) s retEvents
  let hist := ((h ++ [reply]) ++ middle) ++ [back]
  have rp : hist[h.length]? = some reply := by simp [hist]
  have rt : hist[((h ++ [reply]) ++ middle).length]? = some back := by simp [hist]
  obtain ⟨_,first⟩ := inv.prefix _ _ rp
  obtain ⟨_,second⟩ := inv.prefix _ _ rt
  have replyStep := reached_member_step inv.reached (List.mem_of_getElem? rp)
  have retStep := reached_member_step inv.reached (List.mem_of_getElem? rt)
  obtain ⟨n,obs,_,bounds⟩ := parent_fork_observation first pending nr replyStep
  have parent := pid1_context_across (reached_last_source inv.reached).1 peers
  have regSource : Control.scrubContext resumed = some (Machine.ThreadContext.capture ret) :=
    parent.symm.trans (Control.activeContext active.1 active.2)
  have value : (ret.regValue .rax).toInt = n := by
    have atReply := obs
    dsimp only [reply] at atReply
    cases found : resumed.external.task? pid1 with
    | none => simp [Control.scrubContext,found] at regSource
    | some task =>
      cases phase : task.phase <;>
        simp [Control.scrubContext,found,phase,guard,bind,Option.bind,pure] at regSource
      case user =>
        split at regSource
        · contradiction
        · have val := congrArg (fun c : Machine.ThreadContext => (c.get .rax).toInt) (Option.some.inj regSource)
          simp [Edge.call,call.selected,pending,found,phase,nr] at atReply
          exact val.symm.trans atReply
      case parked ctx =>
        simp [Edge.call,call.selected,pending,found,phase,nr] at atReply
        exact (congrArg (fun c : Machine.ThreadContext => (c.get .rax).toInt) regSource).symm.trans atReply
  obtain ⟨u,run,pc,reg⟩ := fork_wrapper_return second active atRet i read saved
  have both := Step.Result.next.inj (run.symm.trans retStep)
  cases both.1
  exact ⟨pc,both.2.symm,n,obs,(congrArg BitVec.toInt reg).trans value,bounds⟩

end ProvableZdr.Gate.Proof.Cleanup
