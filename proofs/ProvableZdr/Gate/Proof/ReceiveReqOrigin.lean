import ProvableZdr.Gate.Proof.Invariant

namespace ProvableZdr.Gate.Proof.Receive
open Spec Spec.Gate LinuxUser

/-- The release selects END by testing all of R12 at the main entry. -/
def RecordMarker (finish : Bool) (s : KernelState) : Prop :=
  gateUser s ∧ s.RIP = 0x400e89 ∧ (s.regValue .r12 = 6 ↔ finish = true)

private theorem marker_of_entry {finish : Bool} {s : KernelState}
    (entry : enterSite s = some (if finish then .finish else .request)) : RecordMarker finish s := by
  have active : s.external.current = some pid1 := by
    apply Classical.byContradiction
    intro other
    simp [enterSite,other] at entry
  have user : (s.external.task? pid1).any (fun t => t.phase.isUser) = true := by
    apply Classical.byContradiction
    intro other
    simp [enterSite,active,other] at entry
  have ip : s.RIP = 0x400e89 := by
    apply BitVec.toNat_inj.mp
    simp only [enterSite,active,user,beq_self_eq_true,bne,Bool.not_true,Bool.false_or,
      Bool.false_eq_true,ite_false] at entry
    cases finish <;> simp only [Bool.false_eq_true,ite_false,ite_true] at entry
    all_goals generalize atPC : s.RIP.toNat = n at entry
    all_goals repeat first | contradiction | assumption | split at entry
    all_goals first | rfl | contradiction | (split at entry <;> contradiction)
  refine ⟨⟨active,user⟩,ip,?_⟩
  have atMarker : enterSite s = some (if s.regValue .r12 == 6 then .finish else .request) := by
    simp only [enterSite,active,user,ip]
    rfl
  rw [atMarker] at entry
  cases finish <;> by_cases tag : s.regValue .r12 = 6 <;> simp_all

private theorem last_record {target : Site} (other : target ≠ .boot) (h : List Edge)
    (owner : h.foldl (fun site e => (enterSite e.before).getD site) .boot = target) :
    ∃ pre e tail, h = pre ++ e :: tail ∧ enterSite e.before = some target ∧
      ∀ a ∈ tail, enterSite a.before = none := by
  generalize eq : h.reverse = back
  have repr : h = back.reverse := by simpa using congrArg List.reverse eq
  subst h
  clear eq
  induction back with
  | nil => exact (other owner.symm).elim
  | cons last before ih =>
    simp only [List.reverse_cons] at owner ⊢
    simp only [List.foldl_append,List.foldl_cons,List.foldl_nil] at owner
    cases mark : enterSite last.before with
    | some site =>
      have same : site = target := by simpa [mark] using owner
      exact ⟨before.reverse,last,[],rfl,mark.trans (congrArg some same),by simp⟩
    | none =>
      obtain ⟨pre,e,tail,repr,found,clear⟩ := ih (by simpa [mark] using owner)
      refine ⟨pre,e,tail ++ [last],by simp [repr],found,?_⟩
      intro a mem
      rcases List.mem_append.mp mem with old | final
      · exact clear a old
      · simpa only [List.mem_singleton.mp final] using mark

/-- Recover the latest measured entry and its full register test from the
release site alone, even after kernel decisions or nested calls. -/
theorem record_site_origin (finish : Bool) {h s w} (inv : Invariant installed h s w)
    (owner : siteAt h s = if finish then .finish else .request) :
    RecordMarker finish s ∨ ∃ pre e tail prior,
      h = pre ++ e :: tail ∧ Invariant installed pre e.before prior ∧ RecordMarker finish e.before ∧
      enterSite s = none ∧ ∀ a ∈ tail, enterSite a.before = none := by
  unfold siteAt at owner
  cases mark : enterSite s with
  | some target =>
    have same : target = (if finish then Site.finish else .request) := by simpa [mark] using owner
    exact .inl (marker_of_entry (mark.trans (congrArg some same)))
  | none =>
    obtain ⟨pre,e,tail,rfl,found,clear⟩ := last_record (target := if finish then .finish else .request)
      (by cases finish <;> decide) h (by simpa [mark] using owner)
    obtain ⟨old,archive⟩ := inv.prefix pre.length e (by simp)
    exact .inr ⟨pre,e,tail,old,rfl,by simpa using archive,marker_of_entry found,rfl,clear⟩

end ProvableZdr.Gate.Proof.Receive
