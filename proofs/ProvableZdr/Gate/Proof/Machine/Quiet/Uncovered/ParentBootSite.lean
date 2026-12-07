import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.ParentSendHistory
import ProvableZdr.Gate.Proof.Sub.MTruncate.SlotRows
import ProvableZdr.Gate.Proof.Machine.Carried

namespace ProvableZdr.Gate.Proof.QuietRest.ParentWire
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs CallSetup Census Pid1Entries Sub.Kept

set_option maxRecDepth 65536 in
private theorem entry_empty : All.allEntries.all (intoOk [] [0x400000]) = true := by decide +kernel
set_option maxRecDepth 65536 in
private theorem entry_calls : All.allEntries.all (callOk [0x400000]) = true := by decide +kernel

set_option maxHeartbeats 200000 in
private theorem entry_back {h s w d u es ctx} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (step : Engine.step P s d = .next u es) (vis : Control.scrubContext u = some ctx) (pc : ctx.RIP = 0x400000) :
    ∃ old, Control.scrubContext s = some old ∧ old.RIP = 0x400000 := by
  cases inst : parentInstruction ⟨s,d,u,es⟩ with
  | none =>
    cases prev : Control.scrubContext s with
    | some old =>
      have kept := Census.idle_keeps_scrub Receive.pid1VisibleKept_closed inv src.machine step inst prev
      rw [vis] at kept
      cases Option.some.inj kept
      exact ⟨_,rfl,pc⟩
    | none =>
      obtain ⟨q,mem,ret⟩ := hiddenContextInstall (e := ⟨s,d,u,es⟩) inv src.machine step prev vis
      have far : syscallPCs.all (fun p => BitVec.add p 2 != 0x400000) = true := by decide +kernel
      have miss := List.all_eq_true.mp far q mem
      rw [ret.symm.trans pc] at miss
      simp at miss
  | some n =>
    obtain ⟨i,dec,active,_⟩ := parentInstruction_source inst
    change d = .run i at dec
    subst d
    rcases pid1_run_row_or_syscall inv active step with row | ⟨_,_,found,phase,_⟩
    · have on : Control.selected u := ⟨row.current.trans active.1,row.task ▸ active.2⟩
      have eq := Option.some.inj ((Control.activeContext on.1 on.2).symm.trans vis)
      have rip : u.RIP = 0x400000 := (congrArg Machine.ThreadContext.RIP eq).trans pc
      exact (List.not_mem_nil (gate_sources [] [0x400000] entry_empty entry_calls
        (by decide +kernel) (by decide) inv src active step on (by rw [rip]; decide))).elim
    · simp [Control.scrubContext,found,phase,bind,Option.bind] at vis

private theorem unmarked_at_entry {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s) :
    ∀ ctx, Control.scrubContext s = some ctx → ctx.RIP = 0x400000 → ∀ x ∈ h, enterSite x.before = none := by
  apply SourceFacts.carried (X := fun h s => ∀ ctx, Control.scrubContext s = some ctx → ctx.RIP = 0x400000 →
    ∀ x ∈ h, enterSite x.before = none) ?_ ?_ inv src
  · intro _ _ _ _ _ _ _ _ bad; cases bad
  · intro h s w d u es inv src ih step ctx shown pc x mem
    obtain ⟨old,prev,oldPC⟩ := entry_back inv src step shown pc
    rcases List.mem_append.mp mem with prior | now
    · exact ih _ prev oldPC x prior
    obtain rfl := List.mem_singleton.mp now
    cases eq : enterSite s with
    | none => rfl
    | some site =>
      obtain ⟨on,hit⟩ := QuietPid1.enterSite_some (s := s) (by simp [eq])
      have same := Option.some.inj ((Control.activeContext on.1 on.2).symm.trans prev)
      have ip : s.RIP = 0x400000 := (congrArg Machine.ThreadContext.RIP same).trans oldPC
      rw [ip] at hit
      exact absurd hit (by decide)

/-- Any measured row with a marker-free interior inherits its anchor's site. -/
theorem row_owner {r : Row} {h s w site} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (closed : r.closed = true) (bytes : r.bytes = [])
    (hand : ∀ pc ∈ r.byHand, OwnStepKeeps r pc) (dead : ∀ p ∈ r.dead, Never p)
    (off : ∀ p ∈ r.live ++ r.anchors, ∀ n ∈ QuietPid1.sitePCs, ¬ (p.lo ≤ n ∧ n ≤ p.hi))
    (here : ∃ p ∈ r.live, onSpan h (Machine.ThreadContext.capture s) p)
    (atAnchor : ∀ {pre t v}, Invariant installed pre t v → SourceFacts pre t → Control.selected t →
      (∃ p ∈ r.anchors, onSpan pre (Machine.ThreadContext.capture t) p) → siteAt pre t = site)
    (calls : r.returns = []) : siteAt h s = site := by
  have silent {t : KernelState} (p : ∃ p ∈ r.live ++ r.anchors, p.lo ≤ t.RIP.toNat ∧ t.RIP.toNat ≤ p.hi) :
      enterSite t = none := by
    cases eq : enterSite t with
    | none => rfl
    | some mark =>
      obtain ⟨p,mem,bounds⟩ := p
      exact (off _ mem _ (QuietPid1.enterSite_some (s := t) (by simp [eq])).2 bounds).elim
  obtain ⟨pre,e,v,rest,_,split,inv0,_,on,anch,_,_,stay,_⟩ :=
    Row.holds_regs_src _ closed hand bytes dead inv src _ (.inl (Control.activeContext sel.1 sel.2)) here
  obtain ⟨_,p,mem,pos⟩ | ⟨p,mem,_⟩ := anch
  · have owner := atAnchor inv0 (src_prefix src split) on ⟨p,mem,pos⟩
    obtain ⟨q,qm,ql,qh,_⟩ := here
    have clear := silent (t := s) ⟨q,List.mem_append_left _ qm,ql,qh⟩
    have marks : ∀ x ∈ rest, enterSite x.before = none := by
      intro x hx
      cases eq : enterSite x.before with
      | none => rfl
      | some site =>
        obtain ⟨a,b,cut⟩ := List.append_of_mem hx
        obtain ⟨active,hit⟩ := QuietPid1.enterSite_some (s := x.before) (by simp [eq])
        obtain ⟨p,pm,pl,ph,_⟩ := stay a x b cut _ (.inl (Control.activeContext active.1 active.2))
          (List.all_eq_true.mp QuietPid1.sitePCs_reached _ hit)
        exact (off p pm _ hit ⟨pl,ph⟩).elim
    unfold siteAt at owner ⊢
    rwa [split,clear,Option.getD_none,List.foldl_append,List.foldl_cons,
      (privconst% ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.ParentSendHistory
       ProvableZdr.Gate.Proof.QuietRest.ParentWire.site_silent) rest marks]
  · rw [calls] at mem; contradiction

/-- Every CALL target has a finite list of issuing PCs in the measured flow table. -/
def sourcesOf (callee : Nat) : List Nat := Census.Prov.successors.filterMap fun (n,f) =>
  match f with
  | .call target _ => if target = callee then some n else none
  | _ => none

theorem source_of_target {pc callee} (target : Sub.Kept.callTarget pc = some callee) : pc ∈ sourcesOf callee := by
  unfold Sub.Kept.callTarget at target
  cases found : Census.Prov.successors.find? (·.1 == pc) with
  | none => simp [flowAt,found] at target
  | some p =>
    obtain ⟨n,f⟩ := p
    have id : n = pc := by
      have has : (n == pc) = true := List.find?_some (p := fun x : Nat × Census.Prov.Flow => x.1 == pc) found
      exact eq_of_beq has
    subst n
    have mem := List.mem_of_find?_eq_some found
    cases f <;> simp [flowAt,found] at target
    case call t cont =>
      subst t
      exact List.mem_filterMap.mpr ⟨_,mem,by simp⟩

set_option maxRecDepth 65536 in
private theorem heartbeat_caller {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (pc : s.RIP.toNat = 0x40057f) : [0x400ab7] <+: callSites h := by
  have top := (fnTop_of_parts inv (parts_of_src src) (past_of_src src)).top _
    (.inl (Control.activeContext sel.1 sel.2)) (by change ReleasePC.reached s.RIP.toNat = true; rw [pc]; decide)
  change FnAt (callStack h) (fnOf s.RIP.toNat) at top
  rw [pc] at top
  cases stack : callStack h with
  | nil =>
    rw [stack] at top
    change fnOf 0x40057f ∈ rootFns at top
    exact absurd top (by decide)
  | cons fr tail =>
    rw [stack] at top
    change Sub.Kept.callTarget fr.edge.before.RIP.toNat = some (fnOf 0x40057f) at top
    have callers := source_of_target top
    have static : sourcesOf (fnOf 0x40057f) = [0x400ab7] := by decide +kernel
    rw [static] at callers
    have eq := List.mem_singleton.mp callers
    simp [callSites,stack] at eq ⊢
    exact eq.symm

/-- The heartbeat write occurs before the first site marker. -/
theorem heartbeat_site {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (pc : s.RIP.toNat = 0x40057f) : siteAt h s = .boot := by
  apply row_owner (r := Sub.MTruncate.bootRow) inv src sel Sub.MTruncate.bootRow_closed rfl (by simp [Sub.MTruncate.bootRow])
    (by simp [Sub.MTruncate.bootRow]) (by decide +kernel) _ _ rfl
  · exact ⟨⟨0x400560,0x4005e5,[0x400ab7]⟩,by decide,by change 0x400560 ≤ s.RIP.toNat; omega,
      by change s.RIP.toNat ≤ 0x4005e5; omega,heartbeat_caller inv src sel pc⟩
  · intro pre t v inv0 src0 on mark
    obtain ⟨p,pm,lo,hi,_⟩ := mark
    obtain rfl := List.mem_singleton.mp pm
    have ip : t.RIP = 0x400000 := BitVec.eq_of_toNat_eq (Nat.le_antisymm hi lo)
    have clear : enterSite t = none := by simp [enterSite,on.1,on.2,ip,ReleasePC.failHeaders]
    unfold siteAt
    rw [clear,Option.getD_none]
    exact (privconst% ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.ParentSendHistory
      ProvableZdr.Gate.Proof.QuietRest.ParentWire.site_silent) pre
      (unmarked_at_entry inv0 src0 _ (Control.activeContext on.1 on.2) ip) _

end ProvableZdr.Gate.Proof.QuietRest.ParentWire
