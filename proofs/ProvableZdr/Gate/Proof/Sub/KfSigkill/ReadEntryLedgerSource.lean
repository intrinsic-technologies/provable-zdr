import ProvableZdr.Gate.Proof.Sub.KfSigkill.ReadBootRbx
import ProvableZdr.Gate.Proof.Sub.KfSigkill.ReadEntryLoop
import ProvableZdr.Gate.Proof.Sub.KfSigkill.ReadEntryBoot
import ProvableZdr.Gate.Proof.Sub.KfSigkill.ConfigFdServingFrames
import ProvableZdr.Gate.Proof.Sub.MTruncate.RbxSlotProof
import ProvableZdr.Gate.Proof.Sub.MTruncate.Transfers
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.FrameBoundaryFds
import ProvableZdr.Gate.Proof.Sub.Kept.OfSrc
import ProvableZdr.Gate.Proof.Sub.KfSigkill.ServingCloseSource
import ProvableZdr.Gate.Proof.Sub.KfSigkill.ReadBootLedger

namespace ProvableZdr.Gate.Proof.KfSigkill.ConfigFd
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserPrelude LinuxUserProofs
open X86Proofs CallSetup Census Census.Prov Sub.Kept SessionRbxParts

/-- History-local form of activation_path with the source at the boot edge. -/
private theorem activation_prefix (calls : ∀ p ∈ row.live, CallMissesP row p)
    {h s w} (inv : Invariant installed h s w) (src : ReadSrc h s) (past : ReadPast h)
    (boot : ∀ {pre e tail v}, h = pre ++ e :: tail → Invariant installed pre e.before v → Control.selected e.before → e.before.RIP.toNat = 0x400b56 → ∃ ch : SessionFd, ch.live installed e.before ∧ ((e.before.regValue .r15).setWidth 32).toNat = ch.fd)
    (sel : Control.selected s) (ip : s.RIP.toNat = 0x401146) :
    ∃ pre e tail, ∃ ch : SessionFd, h = pre ++ e :: tail ∧
      (∃ i, e.decision = .run i) ∧ Control.selected e.before ∧ e.before.RIP = 0x400b56 ∧ ch.live installed e.before ∧
      (e.before.regValue .r15 |>.setWidth 32).toNat = ch.fd ∧
      ((memLoad s.external 0x44e010 64).setWidth 32).toNat = ch.fd ∧
      ∀ visited x rest, tail = visited ++ x :: rest → OnRow (pre ++ e :: visited) x.before := by
  have holds := Row.holds_of_partsP row row_closed (by simp [row, activeRow]) calls
    (by simp [row, activeRow]) inv src.parts (fun cut => (past cut).parts)
  have on : onSpan h (ctxOf s) ⟨0x400e7a,0x401146,[]⟩ :=
    ⟨by change _ ≤ s.RIP.toNat; rw [ip]; decide, by change s.RIP.toNat ≤ _; rw [ip]; decide,
      List.nil_prefix⟩
  obtain ⟨pre,e,v,tail,i,cut,inv0,dec,sel0,anch,_,bytes,stays,_⟩ :=
    holds _ (here_of sel) ⟨_, by decide, on⟩
  rcases anch with ⟨_,p,mem,pos⟩ | ⟨p,mem,_⟩
  · obtain rfl : p = Span.at 0x400b56 := List.mem_singleton.mp mem
    have pc : e.before.RIP = 0x400b56 := pc_of_at rfl rfl pos.1 pos.2.1
    have earlier : ReadPast pre := fun {q x rest} eq =>
      past (pre := q) (tail := rest ++ e :: tail) (by simp [cut, eq])
    have raw := activated_word inv0 (past cut).parts (fun eq => (earlier eq).parts) sel0 pc
      (anchor_step inv cut dec)
    have word : WordAt s 0x44e010 (e.before.regValue .r15).toNat := by
      refine ⟨raw.1, raw.2.1, fun j small => ?_⟩
      exact (bytes _ ⟨(0x44e010,0x44e018), by simp [row], by dsimp; omega⟩).trans (raw.2.2 j small)
    obtain ⟨ch, live, fd⟩ := boot cut inv0 sel0 (congrArg BitVec.toNat pc)
    exact ⟨pre,e,tail,ch,cut,⟨i, dec⟩,sel0,pc,live,fd,by
      rw [WordAt.memLoad_eq (addr := 0x44e010) (val := e.before.regValue .r15) sel word]
      exact fd,stays⟩
  · simp [row, activeRow] at mem


private theorem config_at {h s w} (inv : Invariant installed h s w) (source : SourceFacts h s)
    (src : ReadSrc h s) (past : ReadPast h)
    (boot : ∀ {pre e tail v}, h = pre ++ e :: tail → Invariant installed pre e.before v → Control.selected e.before → e.before.RIP.toNat = 0x400b56 → ∃ ch : SessionFd, ch.live installed e.before ∧ ((e.before.regValue .r15).setWidth 32).toNat = ch.fd)
    (sel : Control.selected s) (pc : s.RIP.toNat = 0x401146) :
    ∃ ch : SessionFd, ch.live installed s ∧ ((memLoad s.external 0x44e010 64).setWidth 32).toNat = ch.fd := by
  have calls : ∀ p ∈ row.live, CallMissesP row p := calls_of_saved
    (saved_of_issue (issueBounds Sub.MTruncate.priorTransfers_of_machines)) Sub.MTruncate.priorTransfers_of_machines
  obtain ⟨pre, e, tail, ch, cut, run, sel0, pc0, live, fd0, fd, stays⟩ :=
    activation_prefix calls inv src past boot sel pc
  obtain ⟨i, dec⟩ := run
  have start := live_run (past cut).parts live (SessionRbxParts.anchor_step inv cut dec)
  obtain ⟨_, path⟩ := last_segment (cut ▸ inv.reached)
  suffices walk : ∀ {k rest u}, DispatcherPath k rest u →
      ∀ visited : List Edge, tail = visited ++ rest → ch.live installed k →
      ch.live installed u by
    exact ⟨ch, walk path [] rfl start, fd⟩
  intro k rest u edges
  induction edges with
  | nil => intro _ _ old; exact old
  | @cons k d next es rest u step _ _ ih =>
    intro visited whole old
    let x : Edge := ⟨k,d,next,es⟩
    let front := pre ++ e :: visited
    have split : h = front ++ x :: rest := by simpa [front, x, whole] using cut
    obtain ⟨w', archived⟩ := inv.prefix front.length x (by simp [split])
    have inv' : Invariant installed front k w' := by simpa [split, x] using archived
    have past' : ReadPast front := fun {p y after} eq =>
      past (pre := p) (tail := after ++ x :: rest) (by simp [split, eq])
    have active : Serving ch front := ⟨pre,e,visited,rfl,⟨i,dec⟩,sel0,pc0,live,fd0⟩
    exact ih (visited ++ [x]) (by simpa [x] using whole)
      (live_step_at_with_file inv' (past split) past' old step
        (fun call _ nr => servingClose_of_source inv' (Sub.Kept.src_prefix source split) active call nr)
        (fun kind => peer_of_connected ((privconst% ProvableZdr.Gate.Proof.Sub.KfSigkill.ConfigFdServing
          ProvableZdr.Gate.Proof.KfSigkill.ConfigFd.files_after) inv src past split)
          (servingPeers inv' (past split) (stays visited x rest whole) step kind)))

/-- Source form. The boot ledger projection is needed only at this history and its prefixes. -/
theorem readFrameEntry_of_ledger
    (ledger : ∀ {k t}, SourceFacts k t → Boot.BootLedger k t) (rowAt : RecordIngressRow)
    {h s w} (inv : Invariant installed h s w) (source : SourceFacts h s) : Extra.ReadFrameEntry h s := by
  let read {k t} (sx : SourceFacts k t) : ReadSrc k t :=
    ⟨parts_of_src sx, sx.extra.transfers, sx.extra.session⟩
  have ingress {k t v} (ix : Invariant installed k t v) (sx : SourceFacts k t)
      (on : Control.selected t) (ip : t.RIP.toNat = 0x400b56) :
      (monAt installed k).session.pending = .empty ∧
      (∃ ch : SessionFd, ch.live installed t ∧ ((t.regValue .r15).setWidth 32).toNat = ch.fd) ∧
      Extra.SessionConnected k := by
    have sites := (privconst% ProvableZdr.Gate.Proof.Sub.KfSigkill.ReadBootLedger
      ProvableZdr.Gate.Proof.KfSigkill.openSite) ix (read sx) (fun cut => read (src_prefix sx cut))
    obtain ⟨empty,ch,stage,live,fd⟩ := rowAt (ledger sx (sites.boot _ (here_capture on)
      (by change t.RIP.toNat ∈ Sub.Pid1OpenSites.Launch.OpenSite.bootPCs; rw [ip]; decide))) on ip
    refine ⟨empty,⟨ch,live,fd⟩,sessionConnected_of_connects ?_⟩
    rw [stage.2.1]
    simp [Boot.Stage.channels]
  let src := read source
  have past : ReadPast h := fun cut => read (src_prefix source cut)
  intro sel pc
  rcases pc with pc | pc
  · obtain ⟨empty,⟨ch,live,fd⟩,connected⟩ := ingress inv source sel pc
    refine ⟨ch,live,empty_cursor inv.endpoint.refined.machine sel _ empty,fd,?_,connected⟩
    rw [ReadBootRbx.bootRbx inv src past sel pc, rsp_main src.parts sel pc (by decide +kernel)]
  ·
    have sp := rsp_main src.parts sel pc (by decide +kernel)
    obtain ⟨ch, live, fd⟩ := config_at inv source src past (fun cut ix on ip => (ingress ix (Sub.Kept.src_prefix source cut) on ip).2.1) sel pc
    refine ⟨ch, live, empty_cursor inv.endpoint.refined.machine sel _ (Pid1Entries.frameBoundaryAtBack_of_fds inv source sel pc),
      ?_, ?_, ?_⟩
    · rw [reentryConfigWord inv src past sel pc]; exact fd
    · rw [Sub.MTruncate.rbxAtBack_of_boot (Src := ReadSrc) (fun r => r.parts) ReadBootRbx.bootRbx inv src past sel pc, sp]
    · refine connected_since_active inv src past sel ⟨⟨0x400e7a, 0x401146, []⟩, by decide, ?_, ?_,
        List.nil_prefix⟩ (by rw [pc]; decide)
      · change 0x400e7a ≤ s.RIP.toNat; rw [pc]; decide
      · change s.RIP.toNat ≤ 0x401146; rw [pc]; exact Nat.le_refl _

end ProvableZdr.Gate.Proof.KfSigkill.ConfigFd
