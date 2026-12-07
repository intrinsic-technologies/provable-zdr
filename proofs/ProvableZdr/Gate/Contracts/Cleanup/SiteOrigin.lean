import ProvableZdr.Gate.Contracts.Cleanup.Ingress
import ProvableZdr.Gate.Contracts.Cleanup.FlagBranch
import ProvableZdr.Gate.Contracts.Cleanup.StoreFootprint
import ProvableZdr.Gate.Contracts.Cleanup.History

namespace ProvableZdr.Gate.Proof.Cleanup
open Spec Spec.Gate LinuxUser

/-- The three release sites that give ownership to terminal cleanup. -/
def CleanupEntry (s : KernelState) : Prop :=
  Control.selected s ∧ (s.RIP.toNat = ReleasePC.cleanup ∨ s.RIP.toNat = ReleasePC.overflowCleanup ∨
    (s.RIP.toNat = ReleasePC.launchReturn ∧ (s.regValue .rax).msb = true))

private theorem of_marker {s : KernelState} (marked : enterSite s = some .cleanup) : CleanupEntry s := by
  unfold enterSite at marked
  split at marked
  · contradiction
  · rename_i selected
    have active : Control.selected s := by simpa [Control.selected] using selected
    refine ⟨active,?_⟩
    split at marked
    · contradiction
    · split at marked <;> try contradiction
      all_goals try split at marked
      all_goals first
        | solve | cases marked
        | exact .inl (by assumption)
        | exact .inr (.inl (by assumption))
        | exact .inr (.inr ⟨by assumption,by assumption⟩)

private theorem last_marker_rev (h : List Edge)
    (selected : h.reverse.foldl (fun site e => (enterSite e.before).getD site) .boot = .cleanup) :
    ∃ pre e after, h.reverse = pre ++ e :: after ∧ enterSite e.before = some .cleanup ∧
      ∀ q ∈ after, enterSite q.before = none := by
  induction h with
  | nil => contradiction
  | cons e h ih =>
    rw [List.reverse_cons] at selected ⊢
    cases mark : enterSite e.before with
    | some site =>
      simp [List.foldl_append,mark] at selected
      exact ⟨h.reverse,e,[],rfl,selected ▸ mark,by simp⟩
    | none =>
      obtain ⟨pre,x,tail,hist,entry,rest⟩ := ih (by simpa [List.foldl_append,mark] using selected)
      refine ⟨pre,x,tail ++ [e],by simp [hist,List.append_assoc],entry,?_⟩
      intro q mem
      rcases List.mem_append.mp mem with old | last
      · exact rest _ old
      · simpa only [List.mem_singleton.mp last] using mark

/-- Every cleanup-owned state has a measured current entry or a last archived
entry, with a reached invariant at that entry and no intervening site change. -/
theorem reached_cleanup_site {h s w} (inv : Invariant installed h s w) (site : siteAt h s = .cleanup) :
    CleanupEntry s ∨ ∃ pre e after v, h = pre ++ e :: after ∧
      Invariant installed pre e.before v ∧ CleanupEntry e.before ∧
      (∀ q ∈ after, enterSite q.before = none) ∧ enterSite s = none := by
  cases mark : enterSite s with
  | some localSite =>
    have eq : localSite = .cleanup := by simpa [siteAt,mark] using site
    exact .inl (of_marker (eq ▸ mark))
  | none =>
    have origin := last_marker_rev h.reverse (by simpa [siteAt,mark] using site)
    rw [List.reverse_reverse] at origin
    obtain ⟨pre,e,after,rfl,entry,rest⟩ := origin
    obtain ⟨v,src⟩ := inv.prefix pre.length e (by simp)
    exact .inr ⟨pre,e,after,v,rfl,by simpa using src,of_marker entry,rest,rfl⟩

end ProvableZdr.Gate.Proof.Cleanup
