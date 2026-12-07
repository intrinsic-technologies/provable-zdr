import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.ParentBootSite
import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.ParentTransferRows

namespace ProvableZdr.Gate.Proof.QuietRest.ParentWire.Transfer
open Spec Spec.Gate LinuxUser LinuxUserPrelude CallSetup Pid1Entries Sub.Kept

private theorem mark_nonwrite {s : KernelState} (on : Control.selected s) (k : Fin 5)
    (pc : s.RIP.toNat = (leg k).1) : ∃ v, enterSite s = some v ∧ ¬v.writes := by
  have pcs := (show ∀ k : Fin 5, (leg k).1 ∈ [0x400d32,0x400da8,0x400e89,0x400eb5,0x400fb8] by decide) k
  rw [← pc] at pcs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at pcs
  rcases pcs with ip | ip | ip | ip | ip <;> simp [enterSite,on.1,on.2,ip,ReleasePC.failHeaders,Site.writes]
  split <;> decide

private theorem fold_nonwrite (l : List Edge) (site : Site) (start : ¬site.writes)
    (marks : ∀ x ∈ l, ∀ v, enterSite x.before = some v → ¬v.writes) :
    ¬(l.foldl (fun acc e => (enterSite e.before).getD acc) site).writes := by
  induction l generalizing site with
  | nil => exact start
  | cons x l ih =>
    apply ih
    · change ¬((enterSite x.before).getD site).writes
      cases eq : enterSite x.before with
      | none => exact start
      | some v => exact marks x List.mem_cons_self v eq
    · exact fun e mem => marks e (List.mem_cons_of_mem _ mem)

set_option maxRecDepth 65536 in
/-- On the model-file and child-stdin paths the non-READY callers retain their own site. -/
theorem nonready {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (isPipe : Bool) (k : Fin 5) (pc : s.RIP.toNat = transferPC isPipe)
    (chain : [0x400020,(leg k).2.2] <+: callSites h) : ¬(siteAt h s).writes := by
  have coverage := (show ∀ b : Bool, ∀ k : Fin 5, ∃ p ∈ (path b k).live,
    p.lo ≤ transferPC b ∧ transferPC b ≤ p.hi ∧ p.chain = [0x400020,(leg k).2.2] by decide +kernel) isPipe k
  obtain ⟨q,qm,ql,qh,qe⟩ := coverage
  have here : onSpan h (Machine.ThreadContext.capture s) q := ⟨pc ▸ ql,pc ▸ qh,qe ▸ chain⟩
  obtain ⟨pre,e,v,rest,_,split,_,_,sel0,anch,_,_,stay,_⟩ :=
    Row.holds_regs_src _ (closed isPipe k) (by simp [path]) rfl (by simp [path]) inv src _
      (.inl (Control.activeContext sel.1 sel.2)) ⟨q,qm,here⟩
  rcases anch with ⟨_,p,pm,lo,hi,_⟩ | ⟨_,bad,_⟩
  · obtain rfl := List.mem_singleton.mp pm
    obtain ⟨owner,entry,off⟩ := mark_nonwrite sel0 k (Nat.le_antisymm hi lo)
    have now : enterSite s = none := by cases isPipe <;> simp [enterSite,sel.1,sel.2,pc,transferPC,ReleasePC.failHeaders]
    unfold siteAt
    rw [now,Option.getD_none,split,List.foldl_append,List.foldl_cons,entry,Option.getD_some]
    apply fold_nonwrite _ owner off
    intro x hx site mark
    obtain ⟨a,b,cut⟩ := List.append_of_mem hx
    obtain ⟨on,hit⟩ := QuietPid1.enterSite_some (s := x.before) (by simp [mark])
    obtain ⟨p,pm,pl,ph,_⟩ := stay a x b cut _ (.inl (Control.activeContext on.1 on.2))
      (List.all_eq_true.mp QuietPid1.sitePCs_reached _ hit)
    have atMarker := (show ∀ b : Bool, ∀ j : Fin 5, ∀ r ∈ (path b j).live ++ (path b j).anchors,
      ∀ n ∈ QuietPid1.sitePCs, r.lo ≤ n → n ≤ r.hi → n = (leg j).1 by decide +kernel) _ _ _ pm _ hit pl ph
    obtain ⟨other,eq,notWriting⟩ := mark_nonwrite on k atMarker
    cases Option.some.inj (eq.symm.trans mark)
    exact notWriting
  · simp [path] at bad

/-- The two innermost return frames identify one of the six gate_main callers of gate_phase. -/
theorem chain_of_phase {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (reached : ReleasePC.reached s.RIP.toNat = true)
    (fn : fnOf s.RIP.toNat = 0x4011a0) :
    (∃ k, [0x400020,(leg k).2.2] <+: callSites h) ∨ [0x400020,0x400e45] <+: callSites h := by
  have ft := fnTop_of_parts inv (parts_of_src src) (past_of_src src)
  have here := ft.top _ (.inl (Control.activeContext sel.1 sel.2)) reached
  change FnAt (callStack h) (fnOf s.RIP.toNat) at here
  rw [fn] at here
  have linked := ft.linked
  cases cs : callStack h with
  | nil => rw [cs] at here; exact absurd here (by change 0x4011a0 ∉ rootFns; decide)
  | cons g tail =>
    rw [cs] at here linked
    have target : Sub.Kept.callTarget g.edge.before.RIP.toNat = some 0x4011a0 := here
    have members := source_of_target target
    have callers : sourcesOf 0x4011a0 = [0x400020] := by decide +kernel
    rw [callers,List.mem_singleton] at members
    have next : FnAt tail (fnOf g.edge.before.RIP.toNat) := linked.1
    rw [members] at next
    cases tail with
    | nil => exact absurd next (by change fnOf 0x400020 ∉ rootFns; decide)
    | cons f tail =>
      have target' : Sub.Kept.callTarget f.edge.before.RIP.toNat = some 0x400014 := next
      have callers' := source_of_target target'
      have allCallers : ∀ q ∈ sourcesOf 0x400014, (∃ k : Fin 5, q = (leg k).2.2) ∨ q = 0x400e45 := by decide +kernel
      have chainPrefix : [0x400020,f.edge.before.RIP.toNat] <+: callSites h := by
        unfold callSites
        rw [cs,List.map_cons,List.map_cons,members]
        exact ⟨_,rfl⟩
      rcases allCallers _ callers' with ⟨k,ip⟩ | ip
      · exact .inl ⟨k,ip ▸ chainPrefix⟩
      · exact .inr (ip ▸ chainPrefix)

theorem chain_at {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s) (sel : Control.selected s)
    (isPipe : Bool) (pc : s.RIP.toNat = transferPC isPipe) :
    (∃ k, [0x400020,(leg k).2.2] <+: callSites h) ∨ [0x400020,0x400e45] <+: callSites h :=
  chain_of_phase inv src sel (by rw [pc]; cases isPipe <;> decide +kernel) (by rw [pc]; cases isPipe <;> decide)

end ProvableZdr.Gate.Proof.QuietRest.ParentWire.Transfer
