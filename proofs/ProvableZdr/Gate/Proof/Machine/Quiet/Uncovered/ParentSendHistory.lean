import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.ParentFailEntry
import ProvableZdr.Gate.Proof.Machine.Quiet.RestPid1Clock

namespace ProvableZdr.Gate.Proof.QuietRest.ParentWire
open Spec Spec.Gate LinuxUser LinuxUserPrelude Pid1Entries Sub.Kept

/-- The CALL and the inclusive interval of its measured return checks. -/
def sendLeg (k : Fin 5) : Nat × Nat × Nat :=
  (#v[(0x400d8b,0x400d90,0x400d93), (0x400e66,0x400e6b,0x400e6f),
      (0x400f7d,0x400f82,0x400fa9), (0x40107b,0x401080,0x401084),
      (0x40116a,0x40116f,0x40116f)] : Vector (Nat × Nat × Nat) 5)[k]

private def sendRow (k : Fin 5) : Row where
  anchors := [.at (sendLeg k).1]
  live := [⟨0x400160,0x400170,[(sendLeg k).1]⟩, ⟨(sendLeg k).2.1,(sendLeg k).2.2,[]⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem send_closed (k : Fin 5) : (sendRow k).closed = true := by
  revert k; decide +kernel

private def issuePC (e : Edge) : Option Nat :=
  match e.decision with
  | .run _ => if e.before.external.current == some pid1 &&
      (e.before.external.task? pid1).any (·.phase.isUser) &&
      (ReleasePC.headerRead :: ReleasePC.bodyRead :: ReleasePC.frameWrites).contains e.before.RIP.toNat
      then some e.before.RIP.toNat else none
  | _ => none

private theorem issuePC_iff {e n} : issuePC e = some n ↔
    gateUser e.before ∧ (∃ i, e.decision = .run i) ∧
    e.before.RIP.toNat ∈ ReleasePC.headerRead :: ReleasePC.bodyRead :: ReleasePC.frameWrites ∧
    e.before.RIP.toNat = n := by
  cases dec : e.decision <;> simp [issuePC,dec,gateUser,Bool.and_eq_true, and_assoc]

private theorem last_issue {h pre : List Edge} {e rest pc} (split : h = pre ++ e :: rest)
    (yes : issuePC e = some pc) (clear : ∀ x ∈ rest, issuePC x = none) :
    (h.filterMap issuePC).getLast? = some pc := by
  have empty : rest.filterMap issuePC = [] := List.filterMap_eq_nil_iff.mpr clear
  simp [split,List.filterMap_append,yes,empty]

private theorem wire_issue {h pre issued api mode} (last : LastWireCall h pre issued api mode) :
    (h.filterMap issuePC).getLast? = some issued.before.RIP.toNat := by
  obtain ⟨rest,split,sel,dec,pc,free,_⟩ := last
  apply last_issue split (issuePC_iff.mpr ⟨sel,dec,pc,rfl⟩)
  intro x mem
  cases eq : issuePC x with
  | none => rfl
  | some n =>
    obtain ⟨on,ran,hit,_⟩ := issuePC_iff.mp eq
    exact (free x mem on ran hit).elim

private theorem call_nonempty {h s w} (inv : Invariant installed h s w)
    (call : s.RIP.toNat ∈ ReleasePC.frameWrites) : h ≠ [] := by
  cases inv.reached with
  | snoc => simp
  | boot _ loaded =>
    rw [(boot_machine (img := Img.image) rfl loaded).entry] at call
    exact absurd call (by decide)

private theorem writes_of_output {site : Site} {kind} (he : site.output = some kind) :
    site.writes := by
  cases site <;> simp_all [Site.output,Site.writes]

private theorem site_silent (tail : List Edge) (clear : ∀ e ∈ tail, enterSite e.before = none) (a : Site) :
    tail.foldl (fun site e => (enterSite e.before).getD site) a = a := by
  induction tail generalizing a with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldl_cons,clear x List.mem_cons_self,Option.getD_none]
    exact ih (fun e he => clear e (List.mem_cons_of_mem _ he)) a

/-- At each post-write check, the owner and every returned witness refer to its own CALL. -/
theorem send_history (k : Fin 5) {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (zone : (sendLeg k).2.1 ≤ s.RIP.toNat ∧ s.RIP.toNat ≤ (sendLeg k).2.2) :
    (siteAt h s).writes ∧ ∀ {pre issued api mode}, LastWireCall h pre issued api mode →
      issued.before.RIP.toNat = (sendLeg k).1 := by
  let main : Span := ⟨(sendLeg k).2.1,(sendLeg k).2.2,[]⟩
  have on : onSpan h (Machine.ThreadContext.capture s) main := ⟨zone.1,zone.2,List.nil_prefix⟩
  obtain ⟨h0,e,w0,rest,i,split,inv0,dec,on0,anch,_,_,stay,last⟩ :=
    Row.holds_regs_src _ (send_closed k) (by simp [sendRow]) rfl (by simp [sendRow])
      inv src _ (Or.inl (Control.activeContext sel.1 sel.2)) ⟨main,by simp [main,sendRow],on⟩
  obtain ⟨_,p,pm,pos⟩ | ⟨_,bad,_⟩ := anch
  · simp only [sendRow,List.mem_singleton] at pm
    subst pm
    have ip : e.before.RIP.toNat = (sendLeg k).1 := Nat.le_antisymm pos.2.1 pos.1
    have callPC := (show ∀ j : Fin 5, (sendLeg j).1 ∈ ReleasePC.frameWrites by decide) k
    have nonempty := call_nonempty inv0 (ip ▸ callPC)
    obtain ⟨_,f,_,_,_,prepared⟩ := (inv0.endpoint.refined.wire nonempty).prepared on0 (ip ▸ callPC)
    have owner := writes_of_output prepared.owner
    have silent {x : KernelState} (zone' : ∀ mark, enterSite x = some mark →
        ∃ p ∈ (sendRow k).live ++ (sendRow k).anchors, p.lo ≤ x.RIP.toNat ∧ x.RIP.toNat ≤ p.hi) :
        enterSite x = none := by
      cases eq : enterSite x with
      | none => rfl
      | some mark =>
        obtain ⟨p,mp,lo,hi⟩ := zone' mark eq
        have hit := (QuietPid1.enterSite_some (s := x) (by simp [eq])).2
        have avoid := (show ∀ j : Fin 5, ∀ p ∈ (sendRow j).live ++ (sendRow j).anchors,
          ∀ n ∈ QuietPid1.sitePCs, ¬(p.lo ≤ n ∧ n ≤ p.hi) by decide +kernel) _ _ mp _ hit
        exact (avoid ⟨lo,hi⟩).elim
    have marks : ∀ x ∈ rest, enterSite x.before = none := by
      intro x hx
      obtain ⟨a,b,hx⟩ := List.append_of_mem hx
      apply silent
      intro mark eq
      obtain ⟨active,mem⟩ := QuietPid1.enterSite_some (s := x.before) (by simp [eq])
      obtain ⟨p,mp,onp⟩ := stay a x b hx _ (Or.inl (Control.activeContext active.1 active.2))
        (List.all_eq_true.mp QuietPid1.sitePCs_reached _ mem)
      exact ⟨p,mp,onp.1,onp.2.1⟩
    have markNow := silent (x := s) (fun _ _ => ⟨main,List.mem_append_left _ (by simp [main,sendRow]),zone⟩)
    constructor
    · unfold siteAt at owner ⊢
      rwa [split,markNow,Option.getD_none,List.foldl_append,List.foldl_cons,site_silent rest marks]
    · intro pre issued api mode wire
      apply Option.some.inj ((wire_issue wire).symm.trans ?_)
      apply last_issue split (issuePC_iff.mpr ⟨on0,⟨_,dec⟩,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (ip ▸ callPC)),ip⟩)
      intro x hx
      cases eq : issuePC x with
      | none => rfl
      | some n =>
        obtain ⟨active,⟨j,ran⟩,hit,_⟩ := issuePC_iff.mp eq
        obtain ⟨a,b,hx⟩ := List.append_of_mem hx
        have reached := (show ∀ n ∈ ReleasePC.headerRead :: ReleasePC.bodyRead :: ReleasePC.frameWrites,
          ReleasePC.reached n = true by decide +kernel) _ hit
        obtain ⟨p,mp,onp⟩ := stay a x b hx _ (Or.inl (Control.activeContext active.1 active.2)) reached
        rcases List.mem_append.mp mp with live | anchor
        · have avoid := (show ∀ k : Fin 5, ∀ p ∈ (sendRow k).live,
            ∀ n ∈ ReleasePC.headerRead :: ReleasePC.bodyRead :: ReleasePC.frameWrites,
            ¬(p.lo ≤ n ∧ n ≤ p.hi) by decide +kernel) _ _ live _ hit
          exact (avoid ⟨onp.1,onp.2.1⟩).elim
        · exact (last a x b j hx ran active (.inl ⟨reached,p,anchor,onp⟩)).elim
  · simp [sendRow] at bad

end ProvableZdr.Gate.Proof.QuietRest.ParentWire
