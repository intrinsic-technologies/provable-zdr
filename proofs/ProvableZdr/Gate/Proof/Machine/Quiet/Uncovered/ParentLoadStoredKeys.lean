import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.ParentLoadStoredReturn

namespace ProvableZdr.Gate.Proof.QuietRest.ParentWire.Create
open Spec Spec.Gate LinuxUser LinuxUserProofs Sub.Kept

/-- At the gate_phase RET, the source holder may use the verified LOAD inputs at the
earlier marker. The recursive crypto computation ends before the record teardown. -/
def CryptoReturnStores : Prop :=
  ∀ {h s w kw keys}, Invariant installed h s w → SourceFacts h s → Control.selected s →
    s.RIP = 0x4057f5 → [0x400020,0x400fce] <+: callSites h →
    (monAt installed h).session.phase = .creating kw keys →
    ∀ {base mark tail v key body}, h = base ++ mark :: tail → Invariant installed base mark.before v →
      Control.selected mark.before → mark.before.RIP = 0x400fb8 → mark.before.regValue .rsp = 0x44bfa0 →
      outstandingChild base = none → key.size = 32 → body.size = 97 →
      bytesAt mark.before 0x451040 key → bytesAt mark.before 0x4510c0 body →
      openLoad key body = some (kw,keys) → keysAt s keys ∧ bytesAt s 0x4510a0 kw

/-- Bytes established by the crypto computation at the LOAD return supply the creating
CALL, including after a restart. The archived LOAD marker precedes this very return. -/
theorem keyStores_of_return (stores : CryptoReturnStores) : KeyStores := by
  intro h s w kw keys inv src sel pc creating
  obtain ⟨base,mark,bodyTail,v,key,body,start,iv,active,marker,sp,none,ksz,size,keyAt,bodyAt,opened,mon⟩ :=
    inputs_at_call inv src sel pc creating
  obtain ⟨pre,e,tail,q,cut,prior,on,ret,under,keep,clear⟩ := key_return_at_call inv src sel pc
  have before : ∃ suffix, pre = base ++ mark :: suffix := by
    have different : e ≠ mark := by
      rintro rfl
      exact absurd (ret.symm.trans marker) (by decide)
    rcases List.append_eq_append_iff.mp (start.symm.trans cut) with ⟨more,eq,after⟩ | ⟨more,_,after⟩
    · cases more with
      | nil => exact (different (List.cons.inj after).1.symm).elim
      | cons x xs =>
        obtain rfl := (List.cons.inj after).1
        exact ⟨xs,eq⟩
    · cases more with
      | nil => exact (different (List.cons.inj after).1).elim
      | cons x xs =>
        have member : mark ∈ tail := by rw [(List.cons.inj after).2]; simp
        exact (clear mark member active marker).elim
  obtain ⟨more,history⟩ := before
  have endPhase : (monAt installed (pre ++ e :: tail)).session.phase = .creating kw keys := cut ▸ creating
  have fam := (Sub.Pid1FdSources.ModelOpen.creating_prefix pre (e :: tail) (endPhase ▸ trivial)).1
  have same := (Sub.Pid1FdSources.ModelOpen.creating_prefix base (mark :: more) (history ▸ fam)).2 kw keys mon
  obtain ⟨⟨reqLen,repLen,req,rep⟩,wrap⟩ := stores prior (src_prefix src cut) on ret under (history.symm ▸ same)
    history iv active marker sp none ksz size keyAt bodyAt opened
  have wrapLen : kw.size = 16 := (privconst% ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.ParentLoadPhase
    ProvableZdr.Gate.Proof.QuietRest.ParentWire.wrapping_size) opened
  refine ⟨⟨reqLen,repLen,?_,?_⟩,?_⟩
  · apply Receive.bytesAt_of_gateByte_eq req (by omega)
    exact fun j len => keep _ (.inl (by omega))
  · apply Receive.bytesAt_of_gateByte_eq rep (by omega)
    exact fun j len => keep _ (.inl (by omega))
  · apply Receive.bytesAt_of_gateByte_eq wrap (by omega)
    exact fun j len => keep _ (.inr (by omega))

end ProvableZdr.Gate.Proof.QuietRest.ParentWire.Create
