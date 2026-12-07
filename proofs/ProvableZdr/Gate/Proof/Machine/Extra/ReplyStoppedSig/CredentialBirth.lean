import ProvableZdr.Gate.Proof.Machine.Extra.ReplyStoppedSig.CredentialKnown
import ProvableZdr.Gate.Proof.Machine.Extra.ForkBirth
import ProvableZdr.Gate.Proof.Sub.KfFields.CredentialHistory
import ProvableZdr.Gate.Proof.Sub.Kept.OfSrc

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs Syscalls

/-- The positive fork reply creates a task with PID 1's boot credential knowledge.
The subsequent driver sweep and parent completion leave that child row intact. -/
theorem knownIds_at_fork_reply {h s w u es answers tid args} (inv : Invariant installed h s w)
    (src : SourceFacts h s) {call : KernelData.PendingSyscall s.external pid1}
    (pending : s.external.pendingSyscall? pid1 = some call) (nr : Engine.syscallNumber call.entry.context = 57)
    (step : Engine.step P s (.reply answers) = .next u es)
    (observed : (Edge.mk s (.reply answers) u es).call = some ⟨pid1,57,args,some (Int.ofNat tid.val)⟩) :
    ∃ t, u.external.task? tid = some t ∧ KnownIds t.credentials := by
  obtain ⟨v,last,returned,raw,seen,bounds,finalKernel⟩ := ChildTrack.fork_return_rows inv src.machine pending nr step
  have signed : v.toInt = Int.ofNat tid.val :=
    Option.some.inj (congrArg Call.result (Option.some.inj (seen.symm.trans observed)))
  rw [signed] at bounds
  rcases bounds with negative | ⟨pos,small⟩
  · exact (Int.not_lt.mpr (Int.natCast_nonneg _) negative).elim
  have lo : 1 < tid.val := Int.ofNat_lt.mp pos
  have hi : tid.val < pidMaxLimit := Int.ofNat_lt.mp small
  have other : tid ≠ pid1 := fun equal => by have := congrArg Tid.val equal; change tid.val = 1 at this; omega
  obtain ⟨rest,answer,fresh⟩ := fork_answer_of_positive call.selected (by rw [signed]; exact Int.ofNat_lt.mpr (Nat.zero_lt_of_lt lo)) raw
  rw [signed] at answer fresh
  have value : v = BitVec.ofNat 64 tid.val := by simpa using congrArg (BitVec.ofInt 64) signed
  rw [answer,value] at raw
  obtain ⟨p,entry,group,space,table,fs,task,phase,proc,vm,ft,cwd,spec⟩ := fork_success_lookups raw
  obtain ⟨sel,found,issued⟩ := pendingSyscall_lookup call
  have taskAt : s.external.currentTask? = some call.task := by simp [KernelData.currentTask?,sel,found]
  cases Option.some.inj (task.symm.trans taskAt)
  cases Task.Phase.syscall.inj (phase.symm.trans issued)
  obtain ⟨child,created,cred,parked,_,_,ftCopy,fsCopy,openFiles,pipes,nsmRequests,_⟩ :=
    fork_created_resources_and_credentials sel taskAt issued proc vm ft cwd spec tid.val lo hi fresh rest (Engine.cpuInfo P) raw
  have createdAt : u.external.task? tid = some child := by
    simpa [finalKernel,task?_setTask,other,Ne.symm other] using created
  refine ⟨child,createdAt,?_⟩
  rw [cred,Sub.KfFields.Pid1Credentials.of_prefix inv src.prefixMachine call]
  exact knownIds_init

theorem knownIds_at_birth {pre f tid p w} (birth : ChildTrack.Birth pre f tid p)
    (inv : Invariant installed pre f.before w) (src : SourceFacts pre f.before)
    (step : Engine.step P f.before f.decision = .next f.after f.events) :
    ∃ t, f.after.external.task? tid = some t ∧ KnownIds t.credentials := by
  obtain ⟨args,seen⟩ := birth.2.2.1
  rcases fork_observation_origin seen rfl rfl with ⟨answers,choice,call,ref,nr⟩ | ⟨_,_,_,_,_,row,wait,num⟩
  · obtain ⟨s,d,u,es⟩ := f
    cases choice
    exact knownIds_at_fork_reply inv src ref (BitVec.eq_of_toNat_eq nr) step seen
  · exact (src.machine.pid1Ctx.blocked_number row wait num).elim

end ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases
