import ProvableZdr.Gate.Proof.Sub.ChildAssembly.LaunchActiveCore
import ProvableZdr.Gate.Proof.Sub.ChildAssembly.PostForkNumbers
import ProvableZdr.Gate.Proof.Sub.ChildAssembly.ActiveKeep
import ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Launch.PrepareWalk
import ProvableZdr.Gate.Contracts.Launch.WaitCallRegisters

/-! # Slice C: `LaunchActive`

A saved call at the launch site belongs to an active attempt.

* In the prepare code (`Prepare`) `PrepareSite` (slice A, from `LaunchStarting`) says the session
  is starting the request, and the starting phase has an active attempt
  (`monAt_starting_invariants`).
* After it, the last header is the fork call 0x4037a5 or the no-child cleanup 0x403a61. Before
  that header PID 1 came from the clock header 0x4036db (`clockRow`, a "kept since" row anchored
  there), where the main proof has the session starting (`Pid1Prov.prepClockEntry_of_source`), so the
  monitor had an active attempt. The monitor keeps it across every edge without a `write` of PID 1
  (`ActiveKeep.on_append`). Between the clock header and the last header PID 1 stays on the row,
  which holds no `write`; after the last header its calls are those of `PostForkNumbers`, again no
  `write`. -/

namespace ProvableZdr.Gate.Proof.Sub.ChildAssembly
open Spec Spec.Gate LinuxUser LinuxUser.Machine CallSetup Census.Prov
open Sub.Kept Sub.Pid1OpenSites.Launch

namespace LaunchActiveProof
open PostFork ActiveKeep

theorem clock_holds {h s w} (inv : Invariant installed h s w) : clockRow.Holds h s :=
  Row.holds_regs clockRow clockRow_closed (fun _ m => nomatch m) rfl (fun _ m => nomatch m) inv

/-- PID 1's saved call at the source of an edge. -/
theorem saved_site {h0 : List Edge} {x : Edge} {c : Call} {w} (inv : Invariant installed h0 x.before w)
    (hc : x.call = some c) (who : c.tid = pid1) :
    ∃ task entry, x.before.external.task? pid1 = some task ∧ Saved task.phase entry ∧
      (Engine.syscallNumber entry.context).toNat = c.nr ∧
      Here x.before (Pid1Prov.savedIssueContext entry) ∧
      ((Pid1Prov.savedIssueContext entry).RIP.toNat, c.nr) ∈ Coverage.syscallRows :=
  saved_site_mi (reached_machineInv inv) hc who

/-- On the clock row's stretch no edge is a `write` of PID 1. -/
theorem noWrite_stay {h0 e0 rest tail} {hh : List Edge} {ss : KernelState} {ww}
    (inv : Invariant installed hh ss ww) (split : hh = (h0 ++ e0 :: rest) ++ tail)
    (stay : ∀ pre x post, rest = pre ++ x :: post → ∀ ctx', Here x.before ctx' →
      ReleasePC.reached ctx'.RIP.toNat = true →
      ∃ p ∈ clockRow.live ++ clockRow.anchors, onSpan (h0 ++ e0 :: pre) ctx' p) :
    ∀ x ∈ rest, NoWrite x := by
  intro x mem c hc who nr
  obtain ⟨pre, post, rfl⟩ := List.append_of_mem mem
  have key : hh = (h0 ++ e0 :: pre) ++ x :: (post ++ tail) := by simp [split]
  obtain ⟨v, arch⟩ := inv.prefix (h0 ++ e0 :: pre).length x (by rw [key]; simp)
  have prior : Invariant installed (h0 ++ e0 :: pre) x.before v := by
    simpa only [key, List.take_left] using arch
  obtain ⟨task, entry, _, _, _, here, row⟩ := saved_site prior hc who
  rw [nr] at row
  have pc := write_row _ row rfl
  obtain ⟨p, memP, lo, hi, _⟩ := stay pre x post rfl _ here (by
    have r := syscall_reached _ row
    exact r)
  change p.lo ≤ (Pid1Prov.savedIssueContext entry).RIP.toNat at lo
  change (Pid1Prov.savedIssueContext entry).RIP.toNat ≤ p.hi at hi
  simp only at pc
  rw [pc] at lo hi
  exact clock_noWrite p memP ⟨lo, hi⟩

/-- After the last header no edge is a `write` of PID 1: its calls are those of
`PostForkNumbers`. -/
theorem noWrite_after (numbers : PostForkNumbers) {hA eF restF} {s : KernelState} {w}
    (inv : Invariant installed (hA ++ eF :: restF) s w) (hF : enterSite eF.before = some .launch)
    (none_ : ∀ y ∈ restF, enterSite y.before = none) (notEb5 : eF.before.RIP ≠ 0x400eb5) :
    ∀ x ∈ restF, NoWrite x := by
  intro x mem c hc who nr
  obtain ⟨pre, post, rfl⟩ := List.append_of_mem mem
  have key : hA ++ eF :: (pre ++ x :: post) = (hA ++ eF :: pre) ++ x :: post := by simp
  obtain ⟨v, arch⟩ := inv.prefix (hA ++ eF :: pre).length x (by rw [key]; simp)
  have prior : Invariant installed (hA ++ eF :: pre) x.before v := by
    simpa only [key, List.take_left] using arch
  obtain ⟨task, entry, found, saved, number, _, _⟩ := saved_site prior hc who
  have preNone : ∀ y ∈ pre, enterSite y.before = none :=
    fun y m => none_ y (List.mem_append_left _ m)
  obtain ⟨site, hd⟩ := after_last (hA := hA) hF preNone (none_ x (List.mem_append_right _ List.mem_cons_self))
  have sc : SavedCall (hA ++ eF :: pre) x.before task entry 1 :=
    ⟨site, found, saved, number.trans nr⟩
  have notPrep : ¬ Prepare (hA ++ eF :: pre) x.before := by
    unfold Prepare
    rw [hd]
    exact fun eq => notEb5 (Option.some.inj eq)
  exact absurd (numbers prior sc notPrep) (by decide)

/-! ## The active attempt at the clock header -/

theorem on_clock {h0 : List Edge} {e0 : Edge} {w0} (inv0 : Invariant installed h0 e0.before w0)
    (sel0 : Control.selected e0.before) (rip : e0.before.RIP = 0x4036db) :
    On (monAt installed h0) := by
  obtain ⟨keys, i, phase, _⟩ := (Pid1Prov.prepClockEntry_of_source inv0 inv0.sourceFacts sel0 rip).starting
  obtain ⟨_, act, _⟩ := Proof.Launch.monAt_starting_invariants inv0.endpoint.monitor phase
  exact ⟨by rw [act]; rfl⟩

/-- The post-fork case: the active attempt comes from the clock header. -/
theorem post (numbers : PostForkNumbers) {h s w task entry nr} (inv : Invariant installed h s w)
    (saved : SavedCall h s task entry nr) (notPrep : ¬ Prepare h s) :
    On (monAt installed h) := by
  have off : (enterSite s).isSome = false := by
    unfold enterSite
    rcases saved.saved with ph | ⟨wait, ph⟩ <;>
      simp [saved.found, ph, Task.Phase.isUser]
  have offN : enterSite s = none := by
    cases hE : enterSite s with
    | none => rfl
    | some _ => simp [hE] at off
  obtain ⟨hA, eF, restF, rfl, hF, none_⟩ := last_header saved.site off
  have hd := (after_last (hA := hA) hF none_ offN).2
  have notEb5 : eF.before.RIP ≠ 0x400eb5 := fun eq => notPrep (by unfold Prepare; rw [hd, eq])
  have selF : Control.selected eF.before := PostFork.selected_of_enterSite (by rw [hF]; rfl)
  -- `Since` of the clock row at the last header.
  obtain ⟨v, arch⟩ := inv.prefix hA.length eF (by simp)
  have invF : Invariant installed hA eF.before v := by simpa using arch
  have onF : ∃ p ∈ clockRow.live, onSpan hA (ThreadContext.capture eF.before) p := by
    rcases launch_rip hF with l | f | n
    · exact absurd (BitVec.eq_of_toNat_eq l) notEb5
    · exact ⟨_, List.mem_cons_self, by
        change 0x4036e0 ≤ eF.before.RIP.toNat; rw [f]; decide,
        by change eF.before.RIP.toNat ≤ 0x4037ad; rw [f]; decide, List.nil_prefix⟩
    · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, by
        change 0x403a61 ≤ eF.before.RIP.toNat; rw [n]; decide,
        by change eF.before.RIP.toNat ≤ 0x403a61; rw [n]; decide, List.nil_prefix⟩
  obtain ⟨h0, e0, w0, rest0, i, hEq, inv0, dec, sel0, anch, _, _, stay, _⟩ :=
    clock_holds invF _ (here_capture selF) onF
  subst hEq
  have on0 := on_clock inv0 sel0 (anchor_rip anch)
  have onA : On (monAt installed (h0 ++ e0 :: rest0)) := by
    have := on_append (e0 :: rest0) (fun x m => by
      rcases List.mem_cons.mp m with rfl | m
      · exact noWrite_run dec
      · exact noWrite_stay inv (tail := eF :: restF) rfl stay x m) on0
    simpa using this
  have := on_append (eF :: restF) (fun x m => by
    rcases List.mem_cons.mp m with rfl | m
    · exact noWrite_selected selF
    · exact noWrite_after numbers inv hF none_ notEb5 x m) onA
  simpa using this

end LaunchActiveProof

open LaunchActiveProof ActiveKeep in
/-- Slice C: a saved call at the launch site belongs to an active attempt, given `PrepareSite`'s
`LaunchStarting` and `PostForkNumbers`. -/
theorem launchActive_of (starting : LaunchStarting) (numbers : PostForkNumbers) : LaunchActive := by
  intro h s w task entry nr inv saved
  have active : On (monAt installed h) := by
    by_cases prep : Prepare h s
    · obtain ⟨⟨keys, j, ph⟩, _⟩ := prepareSite starting inv saved prep
      obtain ⟨_, act, _⟩ := Proof.Launch.monAt_starting_invariants inv.endpoint.monitor ph
      exact ⟨by rw [act]; rfl⟩
    · exact post numbers inv saved prep
  obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp active.some
  obtain ⟨q, hq, _⟩ := (Proof.Launch.minv_monAt installed h).active i hi
  exact ⟨i, q, hi, hq⟩

end ProvableZdr.Gate.Proof.Sub.ChildAssembly
