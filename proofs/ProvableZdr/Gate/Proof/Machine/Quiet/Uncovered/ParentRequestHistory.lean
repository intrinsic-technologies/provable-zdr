import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.ParentAfterReady
import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.ParentArmKey

namespace ProvableZdr.Gate.Proof.QuietRest.ParentWire
open Spec Spec.Gate LinuxUser LinuxUserPrelude CallSetup Pid1Entries Sub.Kept Contracts.Reply

private theorem request_marker {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (pc : s.RIP = 0x400e89) : AfterReady (cutMon h).session.phase := by
  have vis := (read_trace inv src).2.1.visible _ (Control.activeContext sel.1 sel.2)
  change Vis s.RIP.toNat h s _ at vis
  rw [pc] at vis
  change ReqAt _ _ _ ∧ _ at vis
  obtain ⟨t,_,_,h0,s0,w0,body,since,_,_,_,_,state⟩ := vis.1
  have state0 := (since.static _ (.inr ⟨by decide,by decide⟩)).symm.trans state
  have stored := since.record
  obtain ⟨tail,rfl,_⟩ := since.tail
  apply after_ready_suffix _ tail
  cases ph : (monAt installed h0).session.phase <;> rw [ph] at stored <;> simp only [RecordMemory] at stored
  case attest => exact absurd ((stateByte stored.1).symm.trans state0) (by decide)
  case load => exact absurd ((stateByte stored.1).symm.trans state0) (by decide)
  case weights => exact absurd ((stateByte stored.1).symm.trans state0) (by decide)
  case ready => trivial

private def start : Row where
  anchors := [.at 0x400e89]
  live := [⟨0x400e90,0x400e9d,[]⟩]

private def finish : Row where
  anchors := [.at 0x400046 [0x400e9d]]
  live := [⟨0x400ea2,0x400ea5,[]⟩]

set_option maxRecDepth 65536 in
private theorem start_closed : start.closed = true := by kept_closed start
set_option maxRecDepth 65536 in
private theorem finish_closed : finish.closed = true := by kept_closed finish

private theorem at_call {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (pc : s.RIP.toNat = 0x400e9d) : AfterReady (cutMon h).session.phase := by
  obtain ⟨pre,e,_,rest,_,split,inv0,_,on,anch,_⟩ := Row.holds_regs_src start start_closed (by simp [start]) rfl
    (by simp [start]) inv src _ (.inl (Control.activeContext sel.1 sel.2))
    ⟨_,List.mem_singleton_self _,by change 0x400e90 ≤ s.RIP.toNat; omega,
      by change s.RIP.toNat ≤ 0x400e9d; omega,List.nil_prefix⟩
  rcases anch with ⟨_,p,mem,lo,hi,_⟩ | ⟨_,bad,_⟩
  · obtain rfl := List.mem_singleton.mp mem
    rw [split]
    exact after_ready_suffix (request_marker inv0 (src_prefix src split) on (BitVec.eq_of_toNat_eq (Nat.le_antisymm hi lo))) _
  · simp [start] at bad

/-- The request's sign branch runs after the session has consumed an input in READY. -/
theorem request_return_after_ready {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (pc : s.RIP = 0x400ea5) : AfterReady (cutMon h).session.phase := by
  obtain ⟨pre,e,_,rest,_,split,inv0,_,on,anch,_⟩ := Row.holds_regs_src finish finish_closed (by simp [finish]) rfl
    (by simp [finish]) inv src _ (.inl (Control.activeContext sel.1 sel.2))
    ⟨_,List.mem_singleton_self _,by change 0x400ea2 ≤ s.RIP.toNat; rw [pc]; decide,
      by change s.RIP.toNat ≤ 0x400ea5; rw [pc]; decide,List.nil_prefix⟩
  rcases anch with ⟨_,p,mem,_,_,chain⟩ | ⟨_,bad,_⟩
  · obtain rfl := List.mem_singleton.mp mem
    have member : 0x400e9d ∈ callSites pre := chain.subset List.mem_cons_self
    obtain ⟨f,live,same⟩ := List.mem_map.mp member
    obtain ⟨origin,_,_,selected,_⟩ := callStack_origin live
    obtain ⟨p0,tail,split0⟩ := List.append_of_mem origin
    obtain ⟨v,idx⟩ := inv0.prefix p0.length f.edge (by simp [split0])
    have past : Invariant installed p0 f.edge.before v := by simpa [split0] using idx
    have source := src_prefix src split
    have after := at_call past (src_prefix source split0) selected same
    rw [split,split0]
    exact after_ready_suffix (after_ready_suffix after _) _
  · simp [finish] at bad

end ProvableZdr.Gate.Proof.QuietRest.ParentWire
