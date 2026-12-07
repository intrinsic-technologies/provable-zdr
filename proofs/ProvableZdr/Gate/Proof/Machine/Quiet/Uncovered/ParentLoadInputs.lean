import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.ParentLoadPhase
import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.CreateHistoryPhase

namespace ProvableZdr.Gate.Proof.QuietRest.ParentWire.Create
open Spec Spec.Gate LinuxUser LinuxUserProofs Pid1Entries Sub.Kept

set_option maxRecDepth 65536

/-- An archived LOAD marker on a history ending in the creating phase provides the actual
secret, body, decoded key pair and entry stack of the crypto computation. -/
theorem marker_inputs {h s w kw keys} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (pc : s.RIP = 0x400fb8) (suffix : List Edge)
    (endPhase : (monAt installed (h ++ suffix)).session.phase = .creating kw keys) :
    ∃ key body, s.regValue .rsp = 0x44bfa0 ∧ outstandingChild h = none ∧ key.size = 32 ∧ body.size = 97 ∧
      bytesAt s 0x451040 key ∧ bytesAt s 0x4510c0 body ∧ openLoad key body = some (kw,keys) ∧
      (monAt installed h).session.phase = .creating kw keys := by
  have sp := KfSigkill.rsp_main (parts_of_src src) sel (congrArg BitVec.toNat pc) (by decide +kernel)
  have vis := (read_trace inv src).2.1.visible _ (Control.activeContext sel.1 sel.2)
  change Vis s.RIP.toNat h s _ at vis
  rw [pc] at vis
  change ArrivalAt 4 1 _ _ _ ∧ _ at vis
  obtain ⟨_,_,_,body,since,valid,session,bodyAt,_,state⟩ := vis.1
  obtain ⟨key,phase,_,ksz,original,_⟩ := record_load since.record
    ((since.static _ (.inr ⟨by decide,by decide⟩)).symm.trans state)
  have size : body.size = 97 := by rw [phase] at valid; simpa [lengthOk] using valid
  have keyAt : bytesAt s 0x451040 key :=
    since.bytes original (by omega) fun i hi => .inl ⟨by omega,by omega⟩
  have mon := congrArg Session.phase session.1
  rw [Receive.step_load_frame _ key body phase size] at mon
  obtain ⟨family,keep⟩ := Sub.Pid1FdSources.ModelOpen.creating_prefix h suffix (endPhase ▸ trivial)
  change (monAt installed h).session.phase = _ at mon
  cases opened : openLoad key body with
  | none => rw [opened] at mon; rw [mon] at family; exact family.elim
  | some pair =>
    obtain ⟨kw',keys'⟩ := pair
    rw [opened] at mon
    obtain ⟨rfl,rfl⟩ := Phase.creating.inj ((keep kw' keys' mon).symm.trans endPhase)
    have noChild : outstandingChild h = none := by
      cases found : outstandingChild h with
      | none => rfl
      | some tid => have late := Files.outstanding_post inv found; rw [mon] at late; exact late.elim
    exact ⟨key,body,BitVec.eq_of_toNat_eq sp,noChild,ksz,size,keyAt,bodyAt,opened,mon⟩

/-- The successful creating CALL has a LOAD marker whose actual input buffers decode to
the two keys in its monitor. This is also the source stack for the crypto walk. -/
theorem inputs_at_call {h s w kw keys} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (pc : s.RIP = 0x400fdc)
    (creating : (monAt installed h).session.phase = .creating kw keys) :
    ∃ pre e tail v key body, h = pre ++ e :: tail ∧ Invariant installed pre e.before v ∧
      Control.selected e.before ∧ e.before.RIP = 0x400fb8 ∧ e.before.regValue .rsp = 0x44bfa0 ∧
      outstandingChild pre = none ∧ key.size = 32 ∧ body.size = 97 ∧
      bytesAt e.before 0x451040 key ∧ bytesAt e.before 0x4510c0 body ∧
      openLoad key body = some (kw,keys) ∧ (monAt installed pre).session.phase = .creating kw keys := by
  have where_ : ∃ p ∈ Chunk.loadCreateRow.live, onSpan h (Machine.ThreadContext.capture s) p :=
    ⟨⟨0x400fbf,0x400fe5,[]⟩,by decide,by change 0x400fbf ≤ s.RIP.toNat; rw [pc]; decide,
      by change s.RIP.toNat ≤ 0x400fe5; rw [pc]; decide,List.nil_prefix⟩
  obtain ⟨pre,e,_,tail,_,cut,prior,_,on,anchor,_⟩ := Row.holds_regs_src Chunk.loadCreateRow Chunk.loadCreate_closed
    (by simp [Chunk.loadCreateRow]) rfl (by simp [Chunk.loadCreateRow]) inv src _ (here_capture sel) where_
  have ip : e.before.RIP.toNat = 0x400fb8 := by
    rcases anchor with ⟨_,a,mem,lo,hi,_⟩ | ⟨_,bad,_⟩
    · obtain rfl := List.mem_singleton.mp mem; exact Nat.le_antisymm hi lo
    · simp [Chunk.loadCreateRow] at bad
  have rip : e.before.RIP = 0x400fb8 := BitVec.eq_of_toNat_eq ip
  obtain ⟨key,body,info⟩ := marker_inputs prior (src_prefix src cut) on rip (e :: tail) (cut ▸ creating)
  exact ⟨pre,e,tail,_,key,body,cut,prior,on,rip,info⟩

end ProvableZdr.Gate.Proof.QuietRest.ParentWire.Create
