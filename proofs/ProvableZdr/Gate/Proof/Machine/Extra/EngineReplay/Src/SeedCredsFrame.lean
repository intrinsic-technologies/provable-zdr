import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.SeedCredsKernelSchedule
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.SeedCredsKernelStage
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.SeedCredsKernelParent
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.SeedCredsHistoryBase
import ProvableZdr.Gate.Contracts.Cleanup.History
import ProvableZdr.Gate.Proof.Machine.Extra.ChildForkEmpty
import ProvableZdr.Gate.LinuxLemmas.ExternalPipe

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.SeedCreds
open Spec Spec.Gate LinuxUser LinuxUserProofs KernelFrame Kernel

/-- A child credential observation can change only on a reply. An arbitrary
scheduler choice, network delivery or wait retry keeps this particular TID's row. -/
theorem credentialFrame_of_reply {q : Tid} {h s w e} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (member : e ∈ h)
    (reply : ∀ a, e.decision = .reply a → KeptAt q e.before.external e.after.external) :
    KeptAt q e.before.external e.after.external := by
  have mi := src.prefixMachine e member
  have edge := Cleanup.reached_member_step inv.reached member
  obtain ⟨k,d,u,es⟩ := e
  cases d with
  | run i => exact runAt q (KernelFrame.run mi edge).edits
  | resume tid answers => exact resumeAt q mi edge
  | schedule tid => exact scheduleAt q mi edge
  | network id ev => exact networkAt q mi edge
  | trigger id answers =>
    change Engine.step P k (.trigger id answers) = .next u es at edge
    rw [VM.engine_trigger_unarmed id answers mi.timers.unarmed] at edge
    contradiction
  | externalPipeEnd _ => external_pipe_end
  | reapExternal pid =>
    change Engine.step P k (.reapExternal pid) = .next u es at edge
    obtain ⟨_,facts⟩ := mi.procs
    rw [reapExternal_rejected facts.parents mi.pid1.pid1Process] at edge
    contradiction
  | reply a => exact reply a rfl

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.SeedCreds

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.SeedCreds
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs KernelFrame
open Kernel

/-- PID 1's replies cannot change a live child's credentials. In a child reply
the gate census leaves only the four measured calls outside the ordinary handlers. -/
theorem credentialReply_of_calls {h w s u es answers q}
    (inv : Invariant installed h s w) (src : SourceFacts h s) (tracked : outstandingChild h = some q)
    (resumable : ∃ ctx, Extra.taskResume? s q = some ctx)
    (usual : OrdinaryCredentialCalls q ⟨s,.reply answers,u,es⟩)
    (edge : Engine.step P s (.reply answers) = .next u es) : KeptAt q s.external u.external := by
  have mi := src.machine
  have actor {id t} (found : s.external.task? id = some t) : id = pid1 ∨ id = q := by
    rcases inv.endpoint.refined.lifetime.domain.task id
      (Std.TreeMap.mem_iff_isSome_getElem?.mpr (Option.isSome_of_eq_some found)) with same | other
    · exact .inl same
    · exact .inr (Option.some.inj (other.trans tracked))
  rcases Coverage.reply_cases mi.seccomp edge with ⟨_,_,notify,_⟩ | ⟨tid,cur,branch⟩
  · obtain ⟨_,facts⟩ := mi.procs
    simp [KernelData.notifyParent,facts.noNotification] at notify
  rcases branch with ⟨call,r,pend,ran,completed⟩ | ⟨t,work,r,found,phase,ran,done_⟩ |
    ⟨t,r,found,phase,ran,done_⟩ | ⟨t,ctx,addr,r,found,phase,ran,done_⟩
  · have handled := (KernelFrame.handlerKept mi pend ran).1
    apply Eq.trans (completionAt q handled.2.1 handled.2.2 completed)
    by_cases root : tid = pid1
    · subst tid
      apply parentAt q inv mi call _ ran
      intro nr
      have empty := Extra.ChildTrack.empty_at_pending_fork inv mi (Sub.MTruncate.priorTransfers_of_machines inv src.prefixMachine)
        src.prefixMachine call nr
      rw [tracked] at empty
      contradiction
    · cases (actor (pendingSyscall_lookup call).2.1).resolve_left root
      let number := (Engine.syscallNumber call.entry.context).toNat
      have seen : ∃ c, (Edge.mk s (.reply answers) u es).call = some c ∧ c.tid = q ∧ c.nr = number := by
        simp only [Edge.call,call.selected,pend,Option.bind_eq_bind,Option.bind_some,Option.pure_def]
        exact ⟨_,rfl,rfl,rfl⟩
      obtain ⟨c,observed,id,nr⟩ := seen
      have excluded := nr ▸ usual c observed id
      have census : ∀ n ∈ childGateNumbers ++ Llama2c.allowedNumbers,
          n ∈ [2,3,8,9,10,11,12,16,33,34,41,158,218,228,293,302,318] ∨
          n ∈ [0,1,19,20] ∨ n ∈ [117,119,59,231] := by decide
      rcases census _ (mi.childCalls.pending_number root call) with other | io | bad
      · exact ordinaryAt _ mi call other ran
      · exact ioAt _ mi call io ran
      · exact (excluded bad).elim
  · rcases actor found with rfl | rfl
    · obtain ⟨_,hit,_,alive,_⟩ := mi.pid1.pid1Process.task
      cases Option.some.inj (found.symm.trans hit)
      simp [Task.exitWork,phase] at alive
    · obtain ⟨_,ctx⟩ := resumable
      simp [Extra.taskResume?,found,phase] at ctx
  · exact (KernelFrame.noExecPhase mi found phase).elim
  · exact startAt q mi ran done_

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.SeedCreds
