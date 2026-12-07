import ProvableZdr.Gate.Proof.Sub.ChildExec.CredentialReply
import ProvableZdr.Gate.Proof.Sub.ChildExec.ClaimsKCopy
import ProvableZdr.Gate.LinuxLemmas.Syscall

namespace ProvableZdr.Gate.Proof.Sub.ChildExec
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs Syscalls
open Extra.ChildTrack

private theorem credentials_at_return {s u : KernelState} {r : Syscalls.Result} {tid es value}
    (out : r.outcome = .returns value) (quiet : ∀ t, r.kernel.task? tid = some t → t.signalPending = false)
    (bare : ∀ t, r.kernel.task? tid = some t → t.rseq = none)
    (done_ : Engine.completeSyscall P s tid r = .next u es) :
    (u.external.task? tid).map Task.credentials = (r.kernel.task? tid).map Task.credentials := by
  simp only [Engine.completeSyscall,out,Rseq.guardTransition] at done_
  split at done_ <;> try contradiction
  -- lean-x86: a returned restart code ends at one of two gaps.
  split at done_
  · exact absurd done_ ProvableZdr.Gate.LinuxLemmas.gap_ite_ne_next
  cases pending : r.kernel.pendingSyscall? tid with
  | none => simp [pending] at done_
  | some c =>
    simp only [pending] at done_
    let resumed := Engine.resumeSyscall {s with external := r.kernel} c (Engine.returnFromSyscall c.entry value)
    have found := (pendingSyscall_lookup c).2.1
    have present : resumed.external.task? tid = some {c.task with phase := .user} := by
      simp [resumed,Engine.resumeSyscall,task?_setTask]
    change Engine.deliverSignals P resumed tid r.events = .next u es at done_
    have calm : ({c.task with phase := .user} : Task).signalPending = false := quiet c.task found
    simp only [Engine.deliverSignals,present,calm,Bool.false_eq_true,ite_false] at done_
    have unregistered : ({c.task with phase := .user} : Task).rseq = none := bare c.task found
    rcases Files.unregistered_user_return present unregistered done_ with same | cleared
    · rw [same,present,found]; rfl
    · rw [cleared,task?_modifyTask]; simp [present,found,Rseq.clear]

/-- A recorded zero return from either child setter puts the precise credentials
in its task after signal delivery and the optional rseq refresh. -/
theorem drop_at_reply {h s w u es answers tid} (kind : Setresid.Kind)
    (inv : Invariant installed h s w) (child : tid ≠ pid1) (call : KernelData.PendingSyscall s.external tid)
    (num : Engine.syscallNumber call.entry.context = setresNumber kind)
    (old : call.task.credentials = beforeDrop kind)
    (packet : Setresid.Arguments.decode (Engine.syscallArguments call.entry.context) = dropIds)
    (step : Engine.step P s (.reply answers) = .next u es)
    (seen : (Edge.mk s (.reply answers) u es).call = some
      ⟨tid,(setresNumber kind).toNat,Engine.syscallArguments call.entry.context,some 0⟩) :
    (u.external.task? tid).map Task.credentials = some (dropIds.install kind (beforeDrop kind)) := by
  have mi := inv.sourceFacts.machine
  have allow (c : KernelData.PendingSyscall s.external tid) : Engine.seccompVerdict s.external c = .allow := by
    obtain ⟨_,found,_⟩ := pendingSyscall_lookup c
    simp [Engine.seccompVerdict,mi.seccomp _ c.task found]
  obtain ⟨r,ran,done_⟩ := Files.reply_dispatch_of_allow (fun c _ => allow c) step seen rfl
  change Syscalls.execute s.external (BitVec.ofNat 64 (setresNumber kind).toNat)
    (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r at ran
  rw [BitVec.ofNat_toNat] at ran
  obtain ⟨v,out,change⟩ := credentials_dispatch kind mi.pid1.noKvm call ran
  have source := (pendingSyscall_lookup call).2.1
  have calm := KfSigkill.pending_quiet KfSigkill.pid1ResumeOthers inv call child
  have quiet (t : Task) (found : r.kernel.task? tid = some t) : t.signalPending = false := by
    rcases change with unchanged | ⟨creds,updated⟩
    · rw [unchanged,source] at found; cases found; exact calm
    · simp [updated,task?_setTask] at found
      subst t
      exact calm
  have bare := KernelFrame.handler_unregistered mi call (by rw [num]; exact ran) tid
  obtain ⟨_,_,_,_,shown⟩ := Contracts.Attempt.call_reply (e := ⟨s,.reply answers,u,es⟩) rfl seen
  rw [ClaimsKCopy.callValue_of_quiet_return out quiet bare done_] at shown
  have zero : v = 0 := BitVec.toInt_inj.mp (by simpa using (Option.some.inj shown).symm)
  subst v
  rw [credentials_at_return out quiet bare done_,drop_dispatch kind mi.pid1.noKvm call old packet ran out]
  simp [task?_setTask]

end ProvableZdr.Gate.Proof.Sub.ChildExec
