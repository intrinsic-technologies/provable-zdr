import ProvableZdr.Gate.Proof.Sub.ChildExec.ReporterWriteQueue
import ProvableZdr.Gate.Proof.Sub.ChildExec.ReporterRetryQueue
import ProvableZdr.Gate.Proof.Sub.ChildExec.EmitParent
import ProvableZdr.Gate.Proof.Sub.ChildExec.StatusLive
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Pid1FdsFrame

namespace ProvableZdr.Gate.Proof.Sub.ChildExec
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs Extra Extra.ChildTrack
open Sub.KfFields Sub.ExecIsolation

/-- The reporter writes to its fork's status channel. A fresh write or a retry
there cannot extend the stdout queue, including on a setup failure before dup2. -/
theorem reporterStdoutBound : ReporterStdoutBound := by
  intro h s w u d es tid inv mi turn act other step op stdout id stdoutAt target
  have gate : childExecutable s tid ≠ some 4 := by simpa [engineTurn,act,other,childExecutable] using turn
  obtain ⟨task,found⟩ := actor_task mi act step
  obtain ⟨pre,f,tail,p,ph,cut,birth,live,walk⟩ :=
    incarnation inv.sourceFacts.extra.childTrack inv.endpoint.refined.lifetime.domain other found
  have frame : Sub.Pid1OpenSites.Pid1FdsFrame := fun prior machine =>
    KernelFrame.pid1Fds_frame_at prior machine
      (KernelFrame.AllEntriesBacked.of_prefix prior.reached prior prior.sourceFacts.prefixMachine)
  have channel {k} (res : taskResume? s tid = some k) :
      id ≠ p.status ∧ s.external.pipeHasReader p.status = true :=
    ⟨stdout_ne_status birth walk mi other gate res stdoutAt target,
      statusReaderWhileLive frame inv cut birth live (by rw [res]; rfl)⟩
  suffices keep : SinkDispatch.KeepB id s.external u.external by
    rcases keep with same | gone
    · change Llama2c.pipeBytes u id = Llama2c.pipeBytes s id at same
      rw [same]; exact Nat.le_refl _
    · rw [pipeBytes_gone gone]; exact Nat.zero_le _
  rcases op with ⟨answers,ref,rfl,nr⟩ | ⟨answers,rfl⟩
  · have res := (privconst% ProvableZdr.Gate.Proof.Machine.ExtraDefs ProvableZdr.Gate.Proof.Extra.resume_of_pending) ref
    obtain ⟨apart,reader⟩ := channel res
    have args := reporterWrite inv inv.sourceFacts other gate cut birth live walk
      (mi.childCalls.gate.pending _ other ref gate) nr res
    have num : Engine.syscallNumber ref.entry.context = 1 := BitVec.eq_of_toNat_eq nr
    cases KernelFrame.reply mi step with
    | syscall call r pending ran _ _ _ _ _ _ _ _ _ _ _ _ _ stored =>
      cases Option.some.inj (call.selected.symm.trans ref.selected)
      have eq : call = ref := by obtain ⟨⟨_⟩,_,_⟩ := call; obtain ⟨⟨_⟩,_,_⟩ := ref; rfl
      subst call
      rw [num] at ran
      have pipes := congrArg KernelData.pipes stored.fields
      have same : u.external.pipes = r.kernel.pipes := pipes
      exact (reporterWrite_other mi ref.selected (args.1.symm ▸ args.2.2) reader apart ran).then_pipes same
    | exit r cur row phase =>
      cases Option.some.inj (cur.symm.trans ref.selected)
      have refAt := pendingSyscall_lookup ref
      cases Option.some.inj (row.symm.trans refAt.2.1)
      cases phase.symm.trans refAt.2.2
    | start _ row phase => exact (inv.sourceFacts.extra.prefixRest.noStarting _ _ _ _ row phase).elim
  · obtain ⟨r,ran,_⟩ := Contracts.Sink.resume_run_result step
    obtain ⟨_,facts⟩ := mi.procs
    obtain ⟨_,_,t,entry,wait,_,_,_,hit,phase,_⟩ := SinkResume.trace_pipes
      (Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions) mi.sockets (facts.waits tid) ran
    have res : taskResume? s tid = some ⟨true,entry.returnPoint.rip.toNat,entry.context⟩ := by
      simp [taskResume?,hit,phase]
    rcases walk.last.1.2 gate _ _ _ hit phase with ⟨_,_,rfl⟩ | ⟨_,nr,file,named,rfl⟩
    · exact SinkDispatch.KeepB.of_eq (Quiet.Retry.keptDescriptions step mi.pid1.noKvm
        (.inl (by simp only [Quiet.edgeFootprint,hit,Option.bind_some,Task.heldWait,phase]; rfl))).1
    · obtain ⟨apart,reader⟩ := channel res
      have args := reporterWrite inv inv.sourceFacts other gate cut birth live walk
        (mi.childCalls.gate.waiting _ _ _ other hit (.inl ⟨_,phase⟩) gate) (by rw [nr]; rfl) res
      exact reporterRetry_other mi hit phase (KfSigkill.openFile_of_descriptor named args.2.2)
        reader apart step

end ProvableZdr.Gate.Proof.Sub.ChildExec
