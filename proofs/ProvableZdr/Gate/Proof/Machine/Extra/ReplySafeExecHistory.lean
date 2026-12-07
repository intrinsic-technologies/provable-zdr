import ProvableZdr.Gate.Proof.Machine.Extra.ReplySafeExecNative
import ProvableZdr.Gate.Proof.Sub.ChildExec.ImageTrace

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases.ExecStop
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs Syscalls
open Extra.ChildTrack Sub.ChildExec Sub.SealSite.ChildGate

/-- The saved exec entry is already after the three descriptor replacements,
including when this reply will return an errno or stop on its input. -/
theorem setupAt {h s w tid answers} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (call : KernelData.PendingSyscall s.external tid) (turn : engineTurn s (.reply answers) = false)
    (nr : Engine.syscallNumber call.entry.context = 59) : RecordedPhase h s tid (.setup 3) := by
  have other := (Sub.ExecIsolation.ExecReplyPathProof.child_start src.machine call nr).1
  have gate : childExecutable s tid ≠ some 4 := by
    intro image
    unfold childExecutable at image
    simp [engineTurn,actor,call.selected,other,image] at turn
  obtain ⟨pre,f,tail,p,ph,cut,birth,live,walk⟩ :=
    incarnation src.extra.childTrack inv.endpoint.refined.lifetime.domain other (pendingSyscall_lookup call).2.1
  obtain ⟨j,rfl⟩ := setup_of_pending walk.last call (n := 59) nr (by decide) (by decide) gate
  have dup := dupNumber_of_other_pending call (src.machine.childCalls.gate.pending tid other call gate) (by rw [nr]; decide)
  obtain ⟨rfl,_,_⟩ := pending_post .exec rfl walk.last dup call (by rw [nr]; rfl)
  exact ⟨pre,f,tail,p,cut,birth,live,walk⟩

/-- At a pending exec, both native identity setters have succeeded for this
incarnation and its effective, permitted and ambient capability sets are empty. -/
theorem credentialsAt {h s w tid answers} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (call : KernelData.PendingSyscall s.external tid) (turn : engineTurn s (.reply answers) = false)
    (nr : Engine.syscallNumber call.entry.context = 59) :
    call.task.credentials = dropIds.install .user (beforeDrop .user) := by
  obtain ⟨pre,f,tail,p,cut,birth,live,walk⟩ := setupAt inv src call turn nr
  obtain ⟨_,found,phase⟩ := pendingSyscall_lookup call
  have ordered : OrderedDropsAtExec h s tid := (ImageHistory.ordered_at_exec inv src forkSpill forkEngine call nr).1
  have measured := dropSites_of_order inv ordered cut birth live walk
  have sequence := dropSequence_of_calls inv cut birth live
    ⟨call.task,found,fun work eq => by cases phase.symm.trans eq⟩ measured
  simpa only [credentialRow,found,Option.map_some,Option.some.injEq] using credentials_at_exec inv cut birth sequence

theorem droppedAt {h s w tid answers} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (call : KernelData.PendingSyscall s.external tid) (turn : engineTurn s (.reply answers) = false)
    (nr : Engine.syscallNumber call.entry.context = 59) : Dropped call.task.credentials := by
  rw [credentialsAt inv src call turn nr]
  unfold Dropped
  decide +kernel

end ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases.ExecStop
