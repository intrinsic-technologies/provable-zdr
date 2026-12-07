import ProvableZdr.Gate.Proof.Files.WeightsOpen
import ProvableZdr.Gate.Proof.Files.WeightsReply
import ProvableZdr.Gate.Contracts.Sink.WaitCopy

namespace ProvableZdr.Gate.Proof.Files
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls LinuxUserProofs

private abbrev phaseAt (k : KernelData) (tid : Tid) := (k.task? tid).map Task.phase

private theorem modify_phase (k : KernelData) (id tid : Tid) (f : Task → Task)
    (keep : ∀ t, (f t).phase = t.phase) : phaseAt (k.modifyTask id f) tid = phaseAt k tid := by
  unfold phaseAt
  rw [task?_modifyTask]
  split
  · subst id
    cases k.task? tid <;> simp [keep]
  · rfl

private theorem refresh_phase {k u : KernelData} {id tid}
    (ran : Rseq.refreshIfNotified k id = .ok u) : phaseAt u tid = phaseAt k tid := by
  unfold Rseq.refreshIfNotified at ran
  split at ran
  · exact refresh_relation (fun a b => phaseAt b tid = phaseAt a tid) (fun _ => rfl)
      (fun ab bc => bc.trans ab)
      (fun {k u _ _} copied => by
        have same : u.tasks = k.tasks := congrArg (fun p => p.2.1) (Contracts.Sink.copy_tables copied)
        simp only [phaseAt,KernelData.task?,same])
      (fun k id => modify_phase k id tid _ (fun _ => rfl))
      (fun k id => modify_phase k id tid _ (fun _ => rfl)) ran
  · cases ran; rfl

/-- The optional rseq refresh can write user memory, but it retains the
selected task's user phase and the CPU context containing the return value. -/
theorem quiet_reply_result {s u answers es c} {r : Result} {value : BitVec 64}
    (observed : (Edge.mk s (.reply answers) u es).call = some c) (pid : c.tid = pid1)
    (out : r.outcome = .returns value)
    (quiet : ∀ t, r.kernel.task? pid1 = some t → t.signalPending = false)
    (done_ : Engine.completeSyscall P s pid1 r = .next u es) : c.result = some value.toInt := by
  have owner : s.external.current = some pid1 := (actor_of_call observed).trans (congrArg some pid)
  obtain ⟨caller,task,done_⟩ := quiet_user_return out quiet done_
  let ret := Engine.resumeSyscall {s with external := r.kernel} caller (Engine.returnFromSyscall caller.entry value)
  let resumed := {caller.task with phase := Task.Phase.user}
  change ret.external.task? pid1 = some resumed at task
  change Rseq.onUserReturn pid1 (.next ret r.events) = .next u es at done_
  simp only [Rseq.onUserReturn] at done_
  cases refreshed : Rseq.refreshIfNotified ret.external pid1 with
  | error stop => rw [refreshed] at done_; cases stop <;> contradiction
  | ok k =>
    rw [refreshed] at done_
    have state := (Step.Result.next.inj done_).1.symm
    rw [state] at observed
    have phase : phaseAt k pid1 = some .user := (refresh_phase refreshed).trans (by simp [phaseAt,task,resumed])
    obtain ⟨t,found,mode⟩ := Option.map_eq_some_iff.mp phase
    have rax : (Machine.ThreadContext.capture ret).get .rax = value := by
      change (caller.entry.context.set .rax value).get .rax = value
      simp [Machine.ThreadContext.set,Machine.ThreadContext.get]
    cases initial : s.external.pendingSyscall? pid1 with
    | none => simp [Edge.call,owner,initial] at observed
    | some original =>
      have eq : (Edge.mk s (.reply answers) {ret with external := k} es).call = some
          ⟨pid1,(Engine.syscallNumber original.entry.context).toNat,Engine.syscallArguments original.entry.context,some value.toInt⟩ := by
        simp [Edge.call,owner,initial,found,mode,rax]
      cases Option.some.inj (observed.symm.trans eq)
      rfl

/-- Sparse checkpoint bounds at the end of an earlier writer reply. This
holds even when the return refreshed a registered rseq area. -/
theorem weights_write_reply_contents {h s w answers es c u}
    (inv : Invariant installed h s w) (step : Engine.step P s (.reply answers) = .next u es)
    (observed : (Edge.mk s (.reply answers) u es).call = some c) (pid : c.tid = pid1) (nr : c.nr = 1)
    (desc : Receive.WeightsFileDescriptor ⟨s,.reply answers,u,es⟩ c)
    (storage : WeightsStorage 222 s.external) (bounds : WeightsReplyBound ⟨s,.reply answers,u,es⟩ c)
    (quiet : ∀ r, Syscalls.execute s.external 1 c.args answers (Engine.cpuInfo P) = .ok r →
      ∀ t, r.kernel.task? pid1 = some t → t.signalPending = false) :
    WeightsContentsBound 222 u.external.fileSystem := by
  obtain ⟨r,value,ran,done_,out,finish⟩ := weights_reply_dispatch inv step observed pid nr desc storage bounds
  have actual := quiet_reply_result observed pid out (quiet r ran) done_
  obtain ⟨after,_⟩ := finish actual
  rw [(quiet_complete_frame out (quiet r ran) done_).filesystem]
  exact after.contents

end ProvableZdr.Gate.Proof.Files
