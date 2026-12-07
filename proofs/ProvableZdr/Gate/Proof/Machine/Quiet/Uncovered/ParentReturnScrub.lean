import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.ParentSendScrub

namespace ProvableZdr.Gate.Proof.QuietRest.ParentWire
open Spec Spec.Gate LinuxUser LinuxUserPrelude CallSetup Pid1Entries Pid1Entries.Reply Contracts.Wire

/-- The committed REP already carries the incremented concrete counter and record. -/
theorem rep_scrub_of_full {h s w i u es finish f next} (inv : Invariant installed h s w)
    (hist : h ≠ []) (sel : Control.selected s) (run : Engine.step P s (.run i) = .next u es)
    (quiet : NoEmission h s (.run i) u es) (on : Control.selected u) (pc : u.RIP = 0x40108a)
    (jump : s.RIP = 0x400fa9) (sent : ReturnedSend installed h s w finish (Int.ofNat f.encode.size) f next) :
    WireRefinement installed (h ++ [⟨s,.run i,u,es⟩]) u w := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,finishFull⟩ := sent.completed
  obtain ⟨_,_,_,phase,rec⟩ := finishFull rfl
  rw [ite_eq_left (show s.RIP.toNat = ReleasePC.repCommitted by rw [jump]; rfl)] at rec
  have normal : next ≠ .paused := by rintro rfl; exact rec
  have ext := (Receive.jumpForm_step_exact (.jmp32 0xdc) inv.endpoint.refined.machine sel
    (by rw [jump]; decide) (by rw [jump]; decide) (by rw [jump]; decide +kernel) run).2.1
  apply scrub_of_record inv hist quiet on pc ext
  rw [phase normal]
  exact rec

private theorem fail_cursors {rx a i f b j} (reserve : Reserve rx a i f b j) (kind : f.kind = 0x84) :
    b = a ∧ j = i := by
  cases reserve with
  | fail => exact ⟨rfl,rfl⟩
  | doc => exact ⟨rfl,rfl⟩
  | ready _ enc => exact absurd ((sealReady_kind enc).symm.trans kind) (by decide)
  | reply _ enc => exact absurd ((Contracts.Attempt.sealRep_kind enc).symm.trans kind) (by decide)

/-- A successful recoverable FAIL returns to the saved record with the original reservation cursor. -/
theorem fail_scrub_of_normal {h s w i u es} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (hist : h ≠ []) (sel : Control.selected s) (run : Engine.step P s (.run i) = .next u es)
    (quiet : NoEmission h s (.run i) u es) (on : Control.selected u) (pc : u.RIP = 0x40108a)
    (jump : s.RIP = 0x401084)
    (issueNormal : ∀ {pre issued}, LastWireCall h pre issued installed.vsock →
      (monAt installed pre).session.phase ≠ .sending fail .paused) :
    WireRefinement installed (h ++ [⟨s,.run i,u,es⟩]) u w := by
  obtain ⟨owner,origin⟩ := send_history 3 inv src sel (by rw [jump]; decide)
  obtain ⟨finish,ret,f,next,v,returned,actual,ext,dest⟩ := checked_write_run inv hist sel owner 3 jump i
  rw [run] at actual
  cases actual
  have full : ret = Int.ofNat f.encode.size := by
    apply Classical.byContradiction
    intro short
    rw [ite_eq_right short,pc] at dest
    exact absurd dest (by decide)
  obtain ⟨pre,callPre,issued,post,old,atReturn,ch,b,j,c,_,last,_,_,_,_,pend,finished⟩ := returned.completed
  have which := pend.prepared.kindAtCall pend.pc
  rw [origin last] at which
  have kind : f.kind = 0x84 := (Option.some.inj which).symm
  have fFail : f = fail := by
    have prov := prov_monAt callPre
    rw [pend.prepared.phase] at prov
    rcases prov with ⟨rfl,_⟩ | ⟨doc,_⟩ | ⟨_,enc,_⟩ | ⟨_,_,_,enc,_⟩
    · rfl
    · exact (by decide : (0x81 : UInt8) ≠ 0x84) (doc.symm.trans kind) |>.elim
    · exact (by decide : (0x85 : UInt8) ≠ 0x84) ((sealReady_kind enc).symm.trans kind) |>.elim
    · exact (by decide : (0x82 : UInt8) ≠ 0x84) ((Contracts.Attempt.sealRep_kind enc).symm.trans kind) |>.elim
  have normal : next ≠ .paused := fun ne => issueNormal last (by rw [← fFail,← ne]; exact pend.prepared.phase)
  obtain ⟨_,ready,index,phase,rec⟩ := finished full
  rw [ite_eq_right (show s.RIP.toNat ≠ ReleasePC.repCommitted by rw [jump]; decide)] at rec
  obtain ⟨sameR,sameI⟩ := fail_cursors pend.prepared.authorized kind
  apply scrub_of_record inv hist quiet on pc ext
  have finalPhase := phase normal
  rw [finalPhase]
  cases next <;> simp only [SendRecord] at rec
  case paused => exact (normal rfl).elim
  case ready keys n =>
    have atReady := finalPhase
    have rd := inv.index.ready (.inl (by rw [atReady]; trivial))
    have ix : w.next = n := by
      rcases inv.index.next n (by rw [atReady]; rfl) with eq | ⟨_,_,bad,_⟩
      · exact eq
      · rw [atReady] at bad; cases bad
    simpa only [rd,ix,kind,show (0x84 : UInt8) ≠ 0x82 by decide,ite_false] using rec
  all_goals simpa only [ready,index,sameR,sameI] using rec

end ProvableZdr.Gate.Proof.QuietRest.ParentWire
