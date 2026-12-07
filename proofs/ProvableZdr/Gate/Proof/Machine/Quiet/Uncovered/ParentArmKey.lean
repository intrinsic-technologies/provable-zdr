import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.ParentFailRead
import ProvableZdr.Gate.Contracts.Reply.LoadKey
import ProvableZdr.Gate.Proof.Sub.Kept.Closed

namespace ProvableZdr.Gate.Proof.QuietRest.ParentWire
open Spec Spec.Gate LinuxUser LinuxUserPrelude Pid1Entries Sub.Kept Contracts.Reply

/-- Once LOAD has been consumed, the scalar cannot be needed at a later marker. -/
def PastLoad (h : List Edge) : Prop :=
  ∀ (tail : List Edge) (key : ByteArray), keyOf (cutMon (h ++ tail)).session.phase ≠ some key

theorem PastLoad.append {h} (ended : PastLoad h) (suffix : List Edge) : PastLoad (h ++ suffix) :=
  fun tail key => by simpa only [List.append_assoc] using ended (suffix ++ tail) key

private theorem past_load_of_phase {h} (late : ¬Early (cutMon h).session.phase)
    (clear : keyOf (cutMon h).session.phase = none) : PastLoad h := by
  intro tail key need
  rw [cuts_key_back tail late need] at clear
  contradiction

private def starts : List Nat := [0x400fb8,0x400da8,0x400e89]

private theorem arm_start {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (pc : s.RIP.toNat ∈ starts) : PastLoad h := by
  have vis := (read_trace inv src).2.1.visible _ (Control.activeContext sel.1 sel.2)
  change Vis s.RIP.toNat h s _ at vis
  simp only [starts,List.mem_cons,List.mem_nil_iff,or_false] at pc
  rcases pc with pc | pc | pc <;> rw [pc] at vis
  · change ArrivalAt 4 1 _ _ _ ∧ _ at vis
    obtain ⟨h0,s0,w0,body,since,valid,session,_,_,state⟩ := vis.1
    obtain ⟨key,phase,_⟩ := record_load since.record
      ((since.static _ (.inr ⟨by decide,by decide⟩)).symm.trans state)
    have size : body.size = 97 := by rw [phase] at valid; simpa [lengthOk] using valid
    have now := congrArg Session.phase session.1
    rw [Receive.step_load_frame _ key body phase size] at now
    change (cutMon h).session.phase = _ at now
    cases opened : openLoad key body with
    | none => rw [opened] at now; apply past_load_of_phase <;> simp [now,Early,cls,keyOf]
    | some pair => rcases pair with ⟨kw,keys⟩; rw [opened] at now
                   apply past_load_of_phase <;> simp [now,Early,cls,keyOf]
  · change ArrivalAt 3 2 _ _ _ ∧ _ at vis
    obtain ⟨h0,s0,w0,body,since,_,_,_,_,state⟩ := vis.1
    obtain ⟨kw,keys,j,phase,_⟩ := record_weights since.record
      ((since.static _ (.inr ⟨by decide,by decide⟩)).symm.trans state)
    obtain ⟨tail,rfl,_⟩ := since.tail
    apply PastLoad.append _ tail
    change (cutMon h0).session.phase = _ at phase
    apply past_load_of_phase <;> simp [phase,Early,cls,keyOf]
  · change ReqAt _ _ _ ∧ _ at vis
    obtain ⟨t,_,_,h0,s0,w0,body,since,_,_,_,_,state⟩ := vis.1
    have state0 := (since.static _ (.inr ⟨by decide,by decide⟩)).symm.trans state
    have stored := since.record
    obtain ⟨tail,rfl,_⟩ := since.tail
    apply PastLoad.append _ tail
    cases ph : (monAt installed h0).session.phase <;> rw [ph] at stored <;> simp only [RecordMemory] at stored
    case attest => exact absurd ((stateByte stored.1).symm.trans state0) (by decide)
    case load => exact absurd ((stateByte stored.1).symm.trans state0) (by decide)
    case weights => exact absurd ((stateByte stored.1).symm.trans state0) (by decide)
    case ready =>
      change (cutMon h0).session.phase = _ at ph
      apply past_load_of_phase <;> simp [ph,Early,cls,keyOf]

private def armRow : Row where
  anchors := [.at 0x400fb8, .at 0x400da8, .at 0x400e89,
    .at 0x400046 [0x400dbe], .at 0x400046 [0x400e45], .at 0x400046 [0x400e9d],
    .at 0x400046 [0x400eca], .at 0x400046 [0x400fce], .at 0x4003c8 [0x400fdc],
    .at 0x40034b [0x400f56], .at 0x400170 [0x400e66], .at 0x400170 [0x400f7d],
    .at 0x400170 [0x40116a]]
  live := [⟨0x400daf,0x400e75,[]⟩, ⟨0x400e90,0x400fa9,[]⟩, ⟨0x400fbf,0x40105a,[]⟩,
    ⟨0x40114b,0x40116f,[]⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem arm_closed : armRow.closed = true := by kept_closed armRow

/-- Main-loop positions dominated by one of the three post-LOAD entries. -/
def afterLoadPC (n : Nat) : Bool :=
  armRow.live.any fun p => decide (p.lo ≤ n ∧ n ≤ p.hi) && p.chain.isEmpty

/-- A return to a live span recovers the archived CALL from its frame.
The three arms may make any number of calls before reaching the failure branch. -/
theorem past_load_at_main {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (pc : afterLoadPC s.RIP.toNat = true) : PastLoad h := by
  obtain ⟨p,mem,test⟩ := List.any_eq_true.mp pc
  obtain ⟨bounds,empty⟩ := (Bool.and_eq_true _ _).mp test
  obtain ⟨lo,hi⟩ := of_decide_eq_true bounds
  have here : onSpan h (Machine.ThreadContext.capture s) p :=
    ⟨lo,hi,by rw [List.isEmpty_iff.mp empty]; exact List.nil_prefix⟩
  obtain ⟨h0,e,w0,rest,i,split,inv0,_,sel0,anch,_⟩ :=
    Row.holds_regs_src armRow arm_closed (by simp [armRow]) rfl (by simp [armRow]) inv src _
      (Or.inl (Control.activeContext sel.1 sel.2)) ⟨p,mem,here⟩
  obtain ⟨_,a,ma,pos⟩ | ⟨_,bad,_⟩ := anch
  · have anchor := (show ∀ a ∈ armRow.anchors,
        (a.lo ∈ starts ∧ a.lo = a.hi) ∨ ∃ n ∈ a.chain, afterLoadPC n = true by decide +kernel) _ ma
    have src0 := src_prefix src split
    rw [split]
    apply PastLoad.append _ (e :: rest)
    rcases anchor with ⟨start,eq⟩ | ⟨n,inChain,nPC⟩
    · apply arm_start inv0 src0 sel0
      have lo : a.lo ≤ e.before.RIP.toNat := pos.1
      have hi : e.before.RIP.toNat ≤ a.hi := pos.2.1
      simpa only [show e.before.RIP.toNat = a.lo by omega] using start
    · have member := pos.2.2.subset inChain
      obtain ⟨f,live,same⟩ := List.mem_map.mp member
      obtain ⟨origin,_,_,selected,_⟩ := CallSetup.callStack_origin live
      obtain ⟨pre,tail,split0⟩ := List.append_of_mem origin
      obtain ⟨v,past⟩ := inv0.prefix pre.length f.edge (by simp [split0])
      have earlier : Invariant installed pre f.edge.before v := by simpa [split0] using past
      have ended := past_load_at_main earlier (src_prefix src0 split0) selected (same.symm ▸ nPC)
      rw [split0]
      exact ended.append _
  · simp [armRow] at bad
termination_by h.length
decreasing_by rw [split,split0]; simp

/-- The same monitor exclusion applies anywhere below one of these callers. -/
theorem past_load_under_main {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    {n : Nat} (caller : n ∈ callSites h) (pc : afterLoadPC n = true) : PastLoad h := by
  obtain ⟨f,live,same⟩ := List.mem_map.mp caller
  obtain ⟨origin,_,_,selected,_⟩ := CallSetup.callStack_origin live
  obtain ⟨pre,tail,split⟩ := List.append_of_mem origin
  obtain ⟨v,past⟩ := inv.prefix pre.length f.edge (by simp [split])
  have earlier : Invariant installed pre f.edge.before v := by simpa [split] using past
  have ended := past_load_at_main earlier (src_prefix src split) selected (same.symm ▸ pc)
  rw [split]
  exact ended.append _

theorem PastLoad.inactive {h} (ended : PastLoad h) (tail : List Edge) (s : KernelState) :
    ¬retainsScalar (h ++ tail) s := by
  rintro ⟨_,key,loading⟩
  apply ended tail key
  rcases loading with ph | ⟨_,ph⟩ <;> change (cutMon _).session.phase = _ at ph <;> rw [ph] <;> rfl

/-- A rejected LOAD, WEIGHTS, or request cannot become a FAIL that retains the scalar. -/
theorem arm_reject {h s w i u es} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (on : Control.selected u) (pc : afterLoadPC s.RIP.toNat = true)
    (dest : u.RIP.toNat ∈ ReleasePC.failHeaders) :
    WireRefinement installed (h ++ [⟨s,.run i,u,es⟩]) u w := by
  apply mark_only on (List.mem_append_right _ dest)
  intro key owner loading
  exact ((past_load_at_main inv src sel pc).inactive _ u ⟨owner,key,loading⟩).elim

end ProvableZdr.Gate.Proof.QuietRest.ParentWire
