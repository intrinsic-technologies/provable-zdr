import ProvableZdr.Gate.Proof.Machine.Extra.ReplyStoppedSig.CredentialParent
import ProvableZdr.Gate.Proof.Machine.Extra.ReplyStoppedSig.CredentialExec
import ProvableZdr.Gate.Proof.Machine.Extra.ReplyStoppedSig.CredentialGroup
import ProvableZdr.Gate.Proof.Machine.Extra.ReplyStoppedSig.CredentialStage
import ProvableZdr.Gate.Proof.Machine.Extra.ReplyStoppedSig.CredentialSchedule
import ProvableZdr.Gate.Contracts.Launch.ExecHistory
import ProvableZdr.Gate.Proof.Machine.Extra.ChildForkEmpty
import ProvableZdr.Gate.Proof.Machine.Extra.ReplyStoppedSig.CredentialUpdate
import ProvableZdr.Gate.Proof.Machine.Extra.ReplyStoppedSig.CredentialBirth
import ProvableZdr.Gate.LinuxLemmas.ExternalPipe

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases.CredentialLifetime
open Sub.KfFields
open Spec Spec.Gate LinuxUser LinuxUserProofs KernelFrame

private theorem child {s : KernelState} {tid answers r} (mi : MachineInv s)
    (call : KernelData.PendingSyscall s.external tid) (off : tid ≠ pid1)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) (known : KnownAt tid s.external) : KnownAt tid r.kernel := by
  have census : ∀ n ∈ childGateNumbers ++ Llama2c.allowedNumbers,
      n ∈ [2,3,8,9,10,11,12,16,33,34,41,158,218,228,293,302,318] ∨
      n ∈ [0,1,19,20] ∨ n = 117 ∨ n = 119 ∨ n = 59 ∨ n = 231 := by decide
  rcases census _ (mi.childCalls.pending_number off call) with other | xfer | uid | gid | exec | stop
  · exact transfer (ordinary mi call other ran) known
  · exact transfer (io mi call xfer ran) known
  · exact knownIds_after_setres .user mi.pid1.noKvm call (known _ (Option.get_mem call.present)) ((BitVec.eq_of_toNat_eq (y := ChildTrack.setresNumber .user) uid) ▸ ran)
  · exact knownIds_after_setres .group mi.pid1.noKvm call (known _ (Option.get_mem call.present)) ((BitVec.eq_of_toNat_eq (y := ChildTrack.setresNumber .group) gid) ▸ ran)
  · exact execve mi call off (BitVec.eq_of_toNat_eq exec) ran known
  · exact exit_group mi call (BitVec.eq_of_toNat_eq stop) ran known

theorem step {h s w d u es q} (inv : Invariant installed h s w) (src : SourceFacts h s) (index : outstandingChild h = some q)
    (known : KnownAt q s.external) (edge : Engine.step P s d = .next u es) : KnownAt q u.external := by
  let mi := src.machine
  cases d with
  | run i => exact transfer (run (KernelFrame.run mi edge).edits) known
  | resume tid answers => exact transfer (resume mi edge) known
  | schedule tid => exact transfer (schedule mi edge) known
  | network id ev => exact transfer (network mi edge) known
  | trigger id answers => rw [VM.engine_trigger_unarmed id answers mi.timers.unarmed] at edge; contradiction
  | externalPipeEnd _ => external_pipe_end
  | reapExternal pid =>
    obtain ⟨_,facts⟩ := mi.procs
    rw [reapExternal_rejected facts.parents mi.pid1.pid1Process] at edge
    contradiction
  | reply answers =>
    rcases Coverage.reply_cases mi.seccomp edge with ⟨_,_,notify,_⟩ | ⟨tid,cur,branch⟩
    · obtain ⟨_,facts⟩ := mi.procs
      simp [KernelData.notifyParent,facts.noNotification] at notify
    rcases branch with ⟨call,r,pend,ran,completed⟩ | ⟨t,work,r,found,phase,ran,done_⟩ |
      ⟨t,r,found,phase,ran,done_⟩ | ⟨t,ctx,addr,r,found,phase,ran,done_⟩
    · have handled := (KernelFrame.handlerKept mi pend ran).1
      apply transfer (completion handled.2.1 handled.2.2 completed)
      by_cases root : tid = pid1
      · subst tid
        apply transfer (parent inv mi call _ ran) known
        intro nr
        have none := ChildTrack.empty_at_pending_fork inv mi src.extra.transfers src.prefixMachine call nr
        simp [index] at none
      · have who := inv.endpoint.refined.lifetime.domain.task tid
          (Std.TreeMap.mem_iff_isSome_getElem?.mpr (Option.isSome_of_eq_some (Option.get_mem call.present)))
        have eq : tid = q := Option.some.inj ((who.resolve_left root).trans index)
        subst q
        exact child mi call root ran known
    · exact exit mi cur found phase ran done_ known
    · exact (KernelFrame.noExecPhase mi found phase).elim
    · exact transfer (start mi ran done_) known

end ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases.CredentialLifetime
