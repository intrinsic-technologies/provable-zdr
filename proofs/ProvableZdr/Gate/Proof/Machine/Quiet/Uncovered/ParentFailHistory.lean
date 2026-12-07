import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.ParentRequestHistory
import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.ParentRejectPhase
import ProvableZdr.Gate.Proof.Sub.Kept.BodyLengthCore
import ProvableZdr.Gate.Proof.Sub.SealSite.CallSite
import ProvableZdr.Gate.Proof.Sub.SealSite.ReleaseFold

namespace ProvableZdr.Gate.Proof.QuietRest.ParentWire
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs X86Proofs CallSetup Census Pid1Entries Sub.Kept

private def failRow : Row where
  anchors := [.at 0x400d1b,.at 0x400d2c,.at 0x400da2,.at 0x400e83,.at 0x400fb2,.at 0x400ea5]
  live := [⟨0x401005,0x40107b,[]⟩]

set_option maxRecDepth 65536 in
private theorem fail_closed : failRow.closed = true := by kept_closed failRow

private theorem no_calls {h pre rest : List Edge} {s} {e : Edge} {i} (src : SourceFacts h s) (split : h = pre ++ e :: rest) (dec : e.decision = .run i)
    (stay : ∀ a x b, rest = a ++ x :: b → ∀ ctx, Here x.before ctx → ReleasePC.reached ctx.RIP.toNat = true →
      ∃ p ∈ failRow.live ++ failRow.anchors, onSpan (pre ++ e :: a) ctx p) :
    ∀ y ∈ e :: rest, Sub.SealSite.QuietEdge y := by
  intro y member c called pid
  rcases List.mem_cons.mp member with rfl | live
  · rcases Contracts.Attempt.call_cases called with ⟨_,d,_⟩ | ⟨_,d⟩ <;> rw [dec] at d <;> cases d
  · obtain ⟨a,b,part⟩ := List.append_of_mem live
    have cut : h = (pre ++ e :: a) ++ y :: b := by simp [split,part]
    obtain ⟨_,_,ip,_,_,_,row,here,rip⟩ := Sub.SealSite.call_site_of_machine (src_prefix src cut).machine called pid
    have hit := (show ∀ p ∈ Coverage.syscallRows, ReleasePC.reached p.1 = true by decide +kernel) _ row
    obtain ⟨p,pm,lo,hi,_⟩ := stay a y b part _ here (by rw [rip]; exact hit)
    have outside := (show ∀ q ∈ Coverage.syscallRows, ∀ p ∈ failRow.live ++ failRow.anchors,
      ¬(p.lo ≤ q.1 ∧ q.1 ≤ p.hi) by decide +kernel) _ row _ pm
    rw [rip] at lo hi
    exact (outside ⟨lo,hi⟩).elim

private theorem read_dest {h s w i u es} (inv : Invariant installed h s w) (on : Control.selected s)
    (step : Engine.step P s (.run i) = .next u es) (source : s.RIP.toNat ∈ readRejects)
    (stays : Control.selected u → ReleasePC.reached u.RIP.toNat = true →
      ∃ g, ∃ p ∈ failRow.live ++ failRow.anchors, onSpan g (Machine.ThreadContext.capture u) p) : u.RIP = 0x40105c := by
  have check (a : BitVec 64) (cc : BitVec 4) (disp : BitVec 32) (ip : s.RIP = a)
      (lo : 0x400000 ≤ a.toNat) (hi : a.toNat < 0x407000) (checked : (JumpForm.jcc32 cc disp).check a = true)
      (taken : (JumpForm.jcc32 cc disp).target a = 0x40105c)
      (hit : ReleasePC.reached (BitVec.add a 6).toNat = true)
      (off : (failRow.live ++ failRow.anchors).all (fun p =>
        !(decide (p.lo ≤ (BitVec.add a 6).toNat) && decide ((BitVec.add a 6).toNat ≤ p.hi))) = true) : u.RIP = 0x40105c := by
    obtain ⟨_,ext,_,dst⟩ := Receive.jumpForm_step_exact (.jcc32 cc disp) inv.endpoint.refined.machine on
      (ip ▸ lo) (ip ▸ hi) (ip ▸ checked) step
    change u.RIP = (if X86Proofs.condHolds cc (StatusFlags.ofRFLAGS s.RFLAGS) then _ else BitVec.add s.RIP 6) at dst
    rw [ip,taken] at dst
    split at dst
    · exact dst
    · obtain ⟨g,p,pm,atP⟩ := stays (Receive.selected_of_tables on (by unfold CryptoBridge.KernelTables; rw [ext]))
        (by rw [dst]; exact hit)
      exact (not_on_of_all off (show (Machine.ThreadContext.capture u).RIP.toNat = _ from congrArg BitVec.toNat dst)
        ⟨p,pm,atP⟩).elim
  simp only [readRejects,List.mem_cons,List.not_mem_nil,or_false] at source
  rcases source with ip | ip | ip | ip | ip
  · exact check 0x400d1b 7 0x33b (BitVec.eq_of_toNat_eq ip) (by decide) (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide)
  · exact check 0x400d2c 5 0x32a (BitVec.eq_of_toNat_eq ip) (by decide) (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide)
  · exact check 0x400da2 5 0x2b4 (BitVec.eq_of_toNat_eq ip) (by decide) (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide)
  · exact check 0x400e83 5 0x1d3 (BitVec.eq_of_toNat_eq ip) (by decide) (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide)
  · exact check 0x400fb2 5 0xa4 (BitVec.eq_of_toNat_eq ip) (by decide) (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide)

/-- At the recoverable FAIL writer the terminal LOAD/WEIGHTS rejection cannot be pending. -/
theorem fail_call_normal {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (pc : s.RIP.toNat = 0x40107b) : (monAt installed h).session.phase ≠ .sending fail .paused := by
  have active := here_capture sel
  have here : ∃ p ∈ failRow.live, onSpan h (Machine.ThreadContext.capture s) p :=
    ⟨_,List.mem_singleton_self _,by change 0x401005 ≤ s.RIP.toNat; omega,
      by change s.RIP.toNat ≤ 0x40107b; omega,List.nil_prefix⟩
  obtain ⟨pre,e,v,rest,i,split,inv0,dec,on,anch,_,_,stay,_⟩ := Row.holds_regs_src failRow fail_closed
    (by simp [failRow]) rfl (by simp [failRow]) inv src _ active here
  rcases anch with ⟨_,p,pm,lo,hi,_⟩ | ⟨_,bad,_⟩
  · have shape := (show ∀ q ∈ failRow.anchors, q.lo = q.hi ∧ (q.lo ∈ readRejects ∨ q.lo = 0x400ea5) by decide) _ pm
    have ip : e.before.RIP.toNat = p.lo := Nat.le_antisymm (shape.1 ▸ hi) lo
    have src0 := src_prefix src split
    rw [← ip] at shape
    rcases shape.2 with read | req
    · have run := PhaseSrc.anchor_step inv split dec
      have dst := read_dest inv0 on run read (after_anchor_on inv active here split stay)
      obtain ⟨next,phase,normal⟩ := Reject.normal inv0 src0 on run dst read
      have phase' := Sub.SealSite.quiet_stretch (e :: rest) phase (no_calls src split dec stay)
      rw [split,phase']
      exact fun eq => normal (Phase.sending.inj eq).2
    · rw [split]
      exact (after_ready_suffix (request_return_after_ready inv0 src0 on (BitVec.eq_of_toNat_eq req)) _).nonterminal
  · simp [failRow] at bad

end ProvableZdr.Gate.Proof.QuietRest.ParentWire
