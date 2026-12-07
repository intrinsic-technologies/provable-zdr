import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.ParentActivation
import ProvableZdr.Gate.Proof.Sub.Pid1Table.RunAgreement
import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.CleanupLow
import ProvableZdr.Gate.Proof.Sub.KfSigkill.ConfigFdServingFrames
import ProvableZdr.Gate.Proof.Sub.Kept.SlotLooseFinalSrc
import ProvableZdr.Gate.Proof.Pid1Prov.OutputSpill
import ProvableZdr.Gate.LinuxLemmas.ExternalPipe

namespace ProvableZdr.Gate.Proof.QuietRest.ParentWire
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserPrelude LinuxUserProofs
open CallSetup Census Sub.Kept Sub.Pid1OpenSites Sub.Pid1FdSources PipeSlots KfSigkill.ConfigFd

/-- Descriptor-number projection of Pid1FdSources.SessionSlots.room_of_session. -/
theorem activation_number {L s ch} (agrees : Agrees L s) (old : NsmSock L)
    (session : SessionFd.live ch installed s) : ch.fd = 1 := by
  obtain ⟨⟨g,slot,nsm⟩,free⟩ := old
  obtain ⟨desc,f,opened,sock,_⟩ := session
  simp only [descriptorId,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at desc
  obtain ⟨t,row,table,tabled,entry,number,id⟩ := desc
  have file : descriptorFile? s pid1 ch.fd = some f := by
    simp only [descriptorFile?,row,tabled,Option.bind_eq_bind,Option.bind_some,number,id,opened]
  obtain ⟨l,occupied⟩ := agrees.ledger_of_held row tabled file
  have ne : ch.fd ≠ 0 := by
    intro z
    rw [z] at file
    obtain ⟨actual,found,_,tg⟩ := agrees.held 0 g slot
    have same := Option.some.inj (file.symm.trans found)
    subst actual
    have target := (tg.eq ⟨by rw [nsm]; nofun,by rw [nsm]; nofun,by rw [nsm]; nofun⟩).trans nsm
    change (match f.target with | .socket id => some id | _ => none) = some _ at sock
    rw [target] at sock
    cases sock
  have one : ch.fd = 1 := by
    by_cases e : ch.fd = 1
    · exact e
    · rw [free _ ne e] at occupied
      cases occupied
  exact one

private theorem close_apart {h s w ch} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (active : Activated h) (one : (ch : SessionFd).fd = 1) (call : KernelData.PendingSyscall s.external pid1)
    (nr : Engine.syscallNumber call.entry.context = 3) :
    ch.fd ≠ ((Engine.syscallArguments call.entry.context).arg1.setWidth 32).toNat := by
  have agree : SourceAgreement := fun ix sx => Sub.Pid1Table.ledgerAgrees_of_history ix sx.prefixMachine
  have bss : BssFdStepSrc := Sub.Kept.SlotLoose.bssFdSlotsStep_of_spill_src Pid1Prov.outputSpill
  have low := (privconst% ProvableZdr.Gate.Proof.Sub.Pid1FdSources.CleanupLow
    ProvableZdr.Gate.Proof.Sub.Pid1FdSources.close_after_activation_of_agreement) agree bss inv src active
      (fun _ ix sx ax => activated_held_of_agreement agree bss ix sx ax) call nr
  omega

/-- The concrete session descriptor stays open through every accepted decision
after activation, provided a reply or retry preserves the surviving socket's peer. -/
theorem serving_fd_step {h s w ch d u es} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (active : Activated h) (one : ch.fd = 1) (old : SessionFd.live ch installed s)
    (step : Engine.step P s d = .next u es)
    (peer : ((∃ a, d = .reply a) ∨ ∃ tid a, d = .resume tid a) → SessionFile u ch → PeerKept s u ch) :
    ch.live installed u := by
  have mi := src.machine
  have simple (kind : (∃ answers, d = .reply answers) ∨ ∃ tid answers, d = .resume tid answers)
      (skip : fdReply ⟨s, d, u, es⟩ = none) : ch.live installed u :=
    live_of_frame_with_file (S := fun _ => False)
      (.of_fdsEq (KernelFrame.pid1Fds_frame_at inv mi (KernelFrame.AllEntriesBacked.of_prefix inv.reached inv src.prefixMachine) step kind (noPid1FdCompletion_of_fdReply (e := ⟨s,d,u,es⟩) mi skip)))
      id (peer kind) old
  cases d with
  | run i => exact live_run (Sub.Kept.parts_of_src src) old step
  | schedule tid => exact live_schedule mi old step
  | network id event => exact SessionFd.live_network old step
  | trigger id answers =>
    rw [VM.engine_trigger_unarmed id answers mi.timers.unarmed] at step
    contradiction
  | externalPipeEnd _ => external_pipe_end
  | reapExternal pid =>
    obtain ⟨_, facts⟩ := mi.procs
    rw [reapExternal_rejected facts.parents mi.pid1.pid1Process] at step
    contradiction
  | resume tid a => exact simple (.inr ⟨_, _, rfl⟩) rfl
  | reply answers =>
    cases completed : fdReply ⟨s, .reply answers, u, es⟩ with
    | none => exact simple (.inl ⟨_, rfl⟩) completed
    | some c =>
      simp only [fdReply] at completed
      split at completed <;> try contradiction
      obtain ⟨call, pending, hit⟩ := Option.bind_eq_some_iff.mp completed
      split at hit <;> try contradiction
      rename_i listed
      have noRes := (Sub.Pid1Table.ledgerAgrees_of_history inv src.prefixMachine).noReserved
      exact live_fdReply_with_file inv mi noRes step pending listed (close_apart inv src active one call)
        (peer (.inl ⟨_, rfl⟩)) old

end ProvableZdr.Gate.Proof.QuietRest.ParentWire
