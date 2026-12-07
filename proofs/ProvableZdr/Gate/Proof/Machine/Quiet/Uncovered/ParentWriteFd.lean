import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.ParentSendPeer

namespace ProvableZdr.Gate.Proof.QuietRest.ParentWire
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserPrelude LinuxUserProofs X86Proofs
open CallSetup Census KfSigkill.ConfigFd

/-- On the serving paths, the selected CONFIG word names the same open file and
connected socket as at the first header. This includes the terminal failure path. -/
theorem session_fd {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (on : ∃ p ∈ sessionRow.live, Sub.Kept.onSpan h (ThreadContext.capture s) p) :
    ((memLoad s.external 0x44e010 64).setWidth 32).toNat = 1 ∧
      ∃ ch : SessionFd, ch.fd = 1 ∧ ch.live installed s ∧ Serving ch h := by
  obtain ⟨pre,e,tail,ch,cut,⟨i,dec⟩,on0,pc,live,start,fd,word,_,stays⟩ := session_origin inv src sel on
  obtain ⟨_,prior⟩ := Sub.Pid1FdSources.inv_at inv cut
  have source0 := Sub.Kept.src_prefix src cut
  have agree : Sub.Pid1FdSources.SourceAgreement := fun ix sx => Sub.Pid1Table.ledgerAgrees_of_history ix sx.prefixMachine
  have one := activation_number (agree prior source0)
    (Sub.Pid1FdSources.sessionInit_slots_of_agreement agree prior source0 on0 (congrArg BitVec.toNat pc)) live
  refine ⟨word.trans one,ch,one,?_,pre,e,tail,cut,⟨i,dec⟩,on0,pc,live,fd⟩
  obtain ⟨_,path⟩ := last_segment (cut ▸ inv.reached)
  suffices walk : ∀ {k rest t}, DispatcherPath k rest t → ∀ visited : List Edge, tail = visited ++ rest →
      ch.live installed k → ch.live installed t by
    exact walk path [] rfl start
  intro k rest t edges
  induction edges with
  | nil => exact fun _ _ old => old
  | @cons k d next es rest t step _ _ ih =>
    intro visited whole old
    let x : Edge := ⟨k,d,next,es⟩
    let front := pre ++ e :: visited
    have split : h = front ++ x :: rest := by simpa [front,x,whole] using cut
    obtain ⟨v,snap⟩ := Sub.Pid1FdSources.inv_at inv split
    have sx := Sub.Kept.src_prefix src split
    obtain ⟨_,_,after⟩ := (privconst% ProvableZdr.Gate.Proof.Sub.Pid1FdSources.PipeReturn
      ProvableZdr.Gate.Proof.Sub.Pid1FdSources.source_after) inv src split
    have active : Sub.Pid1FdSources.Activated front := ⟨e,by simp [front],⟨i,dec⟩,on0,pc⟩
    exact ih (visited ++ [x]) (by simpa [x] using whole)
      (serving_fd_step snap sx active one old step (fun kind =>
        peer_of_connected after.extra.stop.files (send_peer snap sx (stays visited x rest whole) step kind)))

end ProvableZdr.Gate.Proof.QuietRest.ParentWire
