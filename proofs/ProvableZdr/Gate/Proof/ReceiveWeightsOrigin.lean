import ProvableZdr.Gate.Proof.Invariant

namespace ProvableZdr.Gate.Proof.Receive
open Spec Spec.Gate LinuxUser LinuxUserProofs

private theorem last_weights (h : List Edge)
    (weights : h.foldl (fun site e => (enterSite e.before).getD site) Site.boot = .weights) :
    ∃ pre e post, h = pre ++ e :: post ∧ enterSite e.before = some .weights ∧
      ∀ a ∈ post, enterSite a.before = none := by
  generalize eq : h.reverse = back
  have repr : h = back.reverse := by simpa using congrArg List.reverse eq
  subst h
  clear eq
  induction back with
  | nil => contradiction
  | cons e xs ih =>
    simp only [List.reverse_cons] at weights ⊢
    rw [List.foldl_append,List.foldl_cons,List.foldl_nil] at weights
    cases mark : enterSite e.before with
    | some site =>
      have eq : site = .weights := by simpa [mark] using weights
      exact ⟨xs.reverse,e,[],rfl,mark.trans (congrArg some eq),by simp⟩
    | none =>
      obtain ⟨pre,first,rest,split,found,clear⟩ := ih (by simpa [mark] using weights)
      refine ⟨pre,first,rest ++ [e],by simp [split],found,?_⟩
      intro a mem
      rcases List.mem_append.mp mem with prior | last
      · exact clear a prior
      · simpa only [List.mem_singleton.mp last] using mark

/-- A WEIGHTS-owned state is at the measured entry or has an archived
WEIGHTS source followed exclusively by steps without a new site marker. -/
theorem weights_site_origin {h s w} (inv : Invariant installed h s w) (site : siteAt h s = .weights) :
    enterSite s = some .weights ∨ ∃ pre first tail prior,
      h = pre ++ first :: tail ∧ Invariant installed pre first.before prior ∧
      enterSite first.before = some .weights ∧ enterSite s = none ∧ ∀ e ∈ tail, enterSite e.before = none := by
  unfold siteAt at site
  cases mark : enterSite s with
  | some actual =>
    have eq : actual = .weights := by simpa [mark] using site
    exact .inl (congrArg some eq)
  | none =>
    obtain ⟨pre,first,tail,rfl,found,clear⟩ := last_weights h (by simpa [mark] using site)
    obtain ⟨prior,archive⟩ := inv.prefix pre.length first (by simp)
    exact .inr ⟨pre,first,tail,prior,rfl,by simpa using archive,found,rfl,clear⟩

theorem weights_marker_pc {s : KernelState} (mark : enterSite s = some .weights) :
    gateUser s ∧ s.RIP = 0x400da8 := by
  have sel : s.external.current = some pid1 := by
    apply Classical.byContradiction
    intro other
    simp [enterSite,other] at mark
  have usr : (s.external.task? pid1).any (fun t => t.phase.isUser) = true := by
    apply Classical.byContradiction
    intro other
    simp [enterSite,sel,other] at mark
  refine ⟨⟨sel,usr⟩,BitVec.toNat_inj.mp ?_⟩
  simp only [enterSite,sel,usr,beq_self_eq_true,bne, Bool.not_true,Bool.false_or,
    Bool.false_eq_true,ite_false] at mark
  generalize atPC : s.RIP.toNat = n at mark
  repeat first | contradiction | assumption | split at mark
  all_goals first | rfl | contradiction | (split at mark <;> contradiction)

end ProvableZdr.Gate.Proof.Receive
