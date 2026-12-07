import ProvableZdr.Gate.Proof.Sub.SealSite.SiteClosed
import ProvableZdr.Gate.Proof.Sub.SealSite.ServingRow
import ProvableZdr.Gate.Proof.Sub.Kept.ReplyOrigin
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.PhaseRows

/-! PID 1's saved syscall on the way to the seal belongs to launch or to the clock sample.
The site fold includes idle edges on the anchor itself. Each such edge re-enters the same site. -/

namespace ProvableZdr.Gate.Proof.Sub.SealSite
open Spec Spec.Gate LinuxUser LinuxUser.Machine CallSetup Sub.Kept

private abbrev launchMarks := [ReleasePC.launch, ReleasePC.fork, ReleasePC.noChild]

/-- Every marker on the row names one of the specified headers. -/
private def markersIn (r : Row) (marks : List Nat) : Bool :=
  (r.live ++ r.anchors).all fun p => sitePCs.all fun pc => !p.has pc || marks.contains pc

private theorem launch_markers : markersIn siteLaunchRow launchMarks = true := by decide +kernel
private theorem clock_markers : markersIn siteClockRow [ReleasePC.clock] = true := by decide +kernel

private theorem fold_site {site : Site} (rest : List Edge)
    (steps : ∀ e ∈ rest, enterSite e.before = none ∨ enterSite e.before = some site) :
    rest.foldl (fun prev e => (enterSite e.before).getD prev) site = site := by
  induction rest with
  | nil => rfl
  | cons e es ih =>
    simp only [List.foldl_cons]
    have tail := ih (fun x mem => steps x (List.mem_cons_of_mem _ mem))
    rcases steps e List.mem_cons_self with eq | eq <;> simpa [eq] using tail

private theorem saved_site {r : Row} {marks : List Nat} {site : Site}
    (check : markersIn r marks = true) (noRet : r.returns = [])
    (anchors : ∀ p ∈ r.anchors, p.lo = p.hi ∧ p.lo ∈ marks)
    (marked : ∀ {s : KernelState}, Control.selected s → s.RIP.toNat ∈ marks →
      enterSite s = some site)
    {h s val} (since : r.Since h s val) (off : enterSite s = none) :
    siteAt h s = site := by
  obtain ⟨pre, e, _, rest, _, rfl, _, _, sel, anch, _, _, stay, _⟩ := since
  have first : enterSite e.before = some site := by
    rcases anch with ⟨_, p, pm, lo, hi, _⟩ | ⟨p, pm, _⟩
    · obtain ⟨same, member⟩ := anchors p pm
      change p.lo ≤ e.before.RIP.toNat at lo
      change e.before.RIP.toNat ≤ p.hi at hi
      have eq : e.before.RIP.toNat = p.lo := by omega
      exact marked sel (eq ▸ member)
    · simp [noRet] at pm
  have restMarks : ∀ x ∈ rest, enterSite x.before = none ∨ enterSite x.before = some site := by
    intro x mem
    by_cases noneAt : enterSite x.before = none
    · exact Or.inl noneAt
    obtain ⟨selected, pc⟩ := enterSite_some noneAt
    obtain ⟨mid, suf, split⟩ := List.append_of_mem mem
    obtain ⟨p, pm, lo, hi, _⟩ := stay mid x suf split _ (here_capture selected)
      (List.all_eq_true.mp sitePCs_reached _ pc)
    have test := List.all_eq_true.mp (List.all_eq_true.mp check p pm) _ pc
    have hit : p.has x.before.RIP.toNat = true := Bool.and_eq_true_iff.mpr
      ⟨decide_eq_true lo, decide_eq_true hi⟩
    exact Or.inr (marked selected (by simpa [hit] using test))
  simpa [siteAt, off, List.foldl_append, first] using fold_site rest restMarks

/-- At any syscall on the serving row, its span occurs in one of the two site rows. -/
private theorem syscall_spans : (servRow.live ++ servRow.anchors).all (fun p =>
    Coverage.syscallRows.all fun pair => !p.has pair.1 ||
      (siteLaunchRow.live.contains p || (siteClockRow.live.contains p && pair.2 == 228))) = true := by
  decide +kernel

theorem serv_call_site {h s w task entry p} (inv : Invariant installed h s w)
    (found : s.external.task? pid1 = some task) (carries : Coverage.Carries task.phase entry)
    (pm : p ∈ servRow.live ++ servRow.anchors) (on : onSpan h (Pid1Prov.savedIssueContext entry) p) :
    siteAt h s = .launch ∨
      siteAt h s = .deadlines ∧ (Engine.syscallNumber entry.context).toNat = 228 := by
  have row := Pid1Entries.Phase.saved_row (parts_of_inv inv).machine found carries
  have test := List.all_eq_true.mp (List.all_eq_true.mp syscall_spans p pm) _ row
  have hit : p.has (Pid1Prov.savedIssueContext entry).RIP.toNat = true :=
    Bool.and_eq_true_iff.mpr ⟨decide_eq_true on.1, decide_eq_true on.2.1⟩
  have here : Here s (Pid1Prov.savedIssueContext entry) := Or.inr ⟨task, entry, found, carries, rfl⟩
  have off : enterSite s = none := by
    apply Classical.byContradiction
    intro mark
    exact Sub.Pid1Stack.noCarries_of_selected (enterSite_some mark).1 found carries
  simp only [hit, Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true,
    List.contains_iff_mem, beq_iff_eq] at test
  rcases test with launch | ⟨clock, number⟩
  · have holds := Row.holds_regs siteLaunchRow siteL_closed (by simp [siteLaunchRow]) rfl
      (fun _ mem _ _ _ inv' parts past _ here' pos =>
        otherArms_never inv' parts past here' ⟨_, mem, pos⟩) inv
    apply Or.inl
    apply saved_site launch_markers rfl _ _ (holds _ here ⟨p, launch, on⟩) off
    · intro p mem
      simp only [siteLaunchRow, List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl | rfl <;> decide
    · intro s sel mem
      simp only [launchMarks, List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with ip | ip | ip <;> simp [enterSite, sel.1, sel.2, ip, ReleasePC.failHeaders] <;> decide
  · have holds := Row.holds_regs siteClockRow siteC_closed (by simp [siteClockRow]) rfl
      (by simp [siteClockRow]) inv
    refine Or.inr ⟨saved_site clock_markers rfl ?_ ?_ (holds _ here ⟨p, clock, on⟩) off, number⟩
    · intro p mem
      simp only [siteClockRow, List.mem_singleton] at mem
      subst p
      decide
    · intro s sel mem
      obtain ip := List.mem_singleton.mp mem
      simp [enterSite, sel.1, sel.2, ip, ReleasePC.failHeaders] <;> decide

end ProvableZdr.Gate.Proof.Sub.SealSite
