import ProvableZdr.Gate.Proof.Sub.Pid1Table.RunAgreement
import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.CleanupLow
import ProvableZdr.Gate.Proof.Sub.KfSigkill.ConfigFdServing
import ProvableZdr.Gate.Proof.Sub.Kept.SlotLooseFinalSrc
import ProvableZdr.Gate.Proof.Pid1Prov.OutputSpill

namespace ProvableZdr.Gate.Proof.KfSigkill.ConfigFd
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserPrelude CallSetup Census Sub.Kept Sub.Pid1OpenSites Sub.Pid1FdSources PipeSlots

/-- Descriptor-number projection of Pid1FdSources.SessionSlots.room_of_session. -/
private theorem session_number {L s ch} (agrees : Agrees L s) (old : NsmSock L)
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

theorem servingClose_of_source {h s w ch} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (serving : Serving ch h)
    (call : KernelData.PendingSyscall s.external pid1) (nr : Engine.syscallNumber call.entry.context = 3) :
    ch.fd ≠ ((Engine.syscallArguments call.entry.context).arg1.setWidth 32).toNat := by
  obtain ⟨pre,e,tail,cut,run,sel,pc,live,_⟩ := serving
  have active : Activated h := ⟨e, by simp [cut], run, sel, pc⟩
  obtain ⟨_,prior⟩ := inv_at inv cut
  have old := src_at src cut
  have agree : SourceAgreement := fun ix sx => Sub.Pid1Table.ledgerAgrees_of_history ix sx.prefixMachine
  have bss : BssFdStepSrc := Sub.Kept.SlotLoose.bssFdSlotsStep_of_spill_src Pid1Prov.outputSpill
  have one := session_number (agree prior old)
    (sessionInit_slots_of_agreement agree prior old sel (by rw [pc]; decide)) live
  have low := (privconst% ProvableZdr.Gate.Proof.Sub.Pid1FdSources.CleanupLow
    ProvableZdr.Gate.Proof.Sub.Pid1FdSources.close_after_activation_of_agreement) agree bss inv src active
      (fun _ ix sx ax => activated_held_of_agreement agree bss ix sx ax) call nr
  omega

end ProvableZdr.Gate.Proof.KfSigkill.ConfigFd
