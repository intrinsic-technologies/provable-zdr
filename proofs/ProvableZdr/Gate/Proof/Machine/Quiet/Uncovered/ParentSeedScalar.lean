import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.ParentPhaseScalar
import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.ParentMarks
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.PhaseRowFacts
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.SiteCaller
import ProvableZdr.Gate.Contracts.Reply.LoadKey

namespace ProvableZdr.Gate.Proof.QuietRest.ParentWire.Scalar
open Spec Spec.Gate LinuxUser LinuxUserProofs Pid1Entries Sub.Kept Contracts.Reply

/-- The ATTEST path up to its last seed store includes getrandom and the crypto calls.
Its saved syscall positions exclude the subsequent NSM ioctl. -/
private def seedRow : Row where
  anchors := [
    ⟨0x400d32,0x400d32,[]⟩]
  live := [
    ⟨0x400d39,0x400d48,[]⟩,
    ⟨0x4011a0,0x4011c0,[0x400020,0x400d48]⟩,
    ⟨0x4013fd,0x401dba,[0x400020,0x400d48]⟩,
    ⟨0x402d20,0x402d70,[0x400020,0x400d48]⟩,
    ⟨0x400014,0x400020,[0x400d48]⟩,
    ⟨0x400140,0x400157,[0x401453,0x400020,0x400d48]⟩,
    ⟨0x4067f0,0x40681e,[0x40194a,0x400020,0x400d48]⟩,
    ⟨0x4067f0,0x40681e,[0x401bed,0x400020,0x400d48]⟩,
    ⟨0x4067f0,0x40681e,[0x401c08,0x400020,0x400d48]⟩,
    ⟨0x4067f0,0x40681e,[0x402d35,0x400020,0x400d48]⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem seed_closed : seedRow.closed = true := by kept_closed seedRow

private def BeforeKey (h : List Edge) : Prop :=
  Early (cutMon h).session.phase ∨ cls (cutMon h).session.phase = .done

private theorem beforeKey_next {h e} (old : BeforeKey h) (empty : (installed.nsm.observe e).2 = []) :
    BeforeKey (h ++ [e]) := by
  obtain ⟨ins,eqS,_,_,_,from_⟩ := observe_shape (cutMon h) e
  unfold BeforeKey
  rw [(Contracts.Reply.monAt_snoc h e).1,eqS]
  rcases old with early | done
  · exact fold_no_nsm ins (fun raw mem => by simpa [empty] using from_ raw mem) early
  · exact .inr (fold_done ins done)

private theorem beforeKey_append {h} (l : List Edge) (old : BeforeKey h)
    (empty : ∀ e ∈ l, (installed.nsm.observe e).2 = []) : BeforeKey (h ++ l) := by
  induction l generalizing h with
  | nil => simpa using old
  | cons e l ih =>
    simpa using ih (beforeKey_next old (empty e List.mem_cons_self))
      (fun x m => empty x (List.mem_cons_of_mem _ m))

private theorem seed_early {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (pc : s.RIP.toNat ∈ seedStores) (chain : [0x400020,0x400d48] <+: callSites h) :
    BeforeKey h := by
  have within : ∀ n ∈ seedStores, 0x402d20 ≤ n ∧ n ≤ 0x402d70 := by decide
  obtain ⟨lo,hi⟩ := within _ pc
  have here : ∃ p ∈ seedRow.live, onSpan h (Machine.ThreadContext.capture s) p :=
    ⟨⟨0x402d20,0x402d70,[0x400020,0x400d48]⟩,by decide,lo,hi,chain⟩
  obtain ⟨pre,e,_,rest,i,split,earlier,dec,on,anch,_,_,stay,_⟩ :=
    Row.holds_regs_src seedRow seed_closed (by simp [seedRow]) rfl (by simp [seedRow])
      inv src _ (.inl (Control.activeContext sel.1 sel.2)) here
  rcases anch with ⟨_,p,pm,pl,ph,_⟩ | ⟨_,bad,_⟩
  · obtain rfl := List.mem_singleton.mp pm
    have ip : e.before.RIP = 0x400d32 := BitVec.eq_of_toNat_eq (Nat.le_antisymm ph pl)
    obtain ⟨body,draw⟩ := attest_drawing (read_trace earlier (src_prefix src split)).2.1 on ip
    have start : BeforeKey pre := .inl (.inr (by change cls (monAt installed pre).session.phase = _; rw [draw]; rfl))
    have anchorEmpty : (installed.nsm.observe e).2 = [] := by
      apply Classical.byContradiction
      intro obs
      obtain ⟨_,_,_,_,_,_,reply,_⟩ := nsm_reply_facts obs
      rw [dec] at reply; cases reply
    rw [split,show pre ++ e :: rest = (pre ++ [e]) ++ rest by simp]
    refine beforeKey_append rest (beforeKey_next start anchorEmpty) ?_
    intro x mem
    apply Classical.byContradiction
    intro obs
    obtain ⟨_,_,_,_,_,_,_,call,parent,nr,_⟩ := nsm_reply_facts obs
    obtain ⟨task,entry,found,carries,number⟩ := carried_of_call call parent
    obtain ⟨a,b,cut⟩ := List.append_of_mem mem
    have all : h = (pre ++ e :: a) ++ x :: b := by simp [split,cut]
    have measured := Phase.saved_row (src_prefix src all).machine found carries
    have numbers : Coverage.syscallRows.all (fun r => r.2 != 16 || r.1 == 0x4000f6) = true := by decide +kernel
    have syscall : (Pid1Prov.savedIssueContext entry).RIP.toNat = 0x4000f6 := by
      simpa [number.symm.trans nr] using List.all_eq_true.mp numbers _ measured
    obtain ⟨q,qm,ql,qh,_⟩ := stay a x b cut _ (.inr ⟨task,entry,found,carries,rfl⟩)
      (by rw [syscall]; decide +kernel)
    rw [syscall] at ql qh
    exact (show ∀ q ∈ seedRow.live ++ seedRow.anchors, ¬(q.lo ≤ 0x4000f6 ∧ 0x4000f6 ≤ q.hi)
      by decide +kernel) _ qm ⟨ql,qh⟩
  · simp [seedRow] at bad

/-- At the four seed stores the attestation has not yet been accepted, or LOAD is already over. -/
theorem seed_wire {h s w i u es} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (quiet : NoEmission h s (.run i) u es) (on : Control.selected u)
    (outside : outsideWire u.RIP.toNat) (pc : s.RIP.toNat ∈ seedStores) :
    WireRefinement installed (h ++ [⟨s,.run i,u,es⟩]) u w := by
  apply wire_inactive on outside
  rcases phase_caller inv src sel (List.mem_append_right _ pc) with chain | done
  · have e := seed_early inv src sel pc chain
    rintro ⟨_,key,ph | ⟨_,ph⟩⟩
    all_goals rw [quiet.2.2.2.2] at ph
    all_goals change Early (monAt installed h).session.phase ∨ cls (monAt installed h).session.phase = .done at e
    all_goals rw [ph] at e; rcases e with (b | b) | b <;> cases b
  · exact done.inactive _ u

end ProvableZdr.Gate.Proof.QuietRest.ParentWire.Scalar
