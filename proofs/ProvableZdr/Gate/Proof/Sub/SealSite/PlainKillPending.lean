import ProvableZdr.Gate.Proof.Sub.SealSite.PlainKillCalls

namespace ProvableZdr.Gate.Proof.Sub.SealSite.Plain
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs X86 X86Proofs Sub.Kept
open Pid1OpenSites.Launch

/-- The context, BSS and monitor agree on the current stage of the kill walk. -/
def KState (h : List Edge) (s : KernelState) (v : ThreadContext) : Prop :=
  ∃ st mb j, KStage st mb v.RIP v.get (fl v).ZF (fl v).CF j ∧ KMem st s j ∧ KMon st mb h j

private theorem kill_pending_checks {h w} {e : Edge} {c i q} (inv : Invariant installed h e.before w)
    (site : siteAt h e.before = .launch) (cs : CallStep h e c i q) (nr : c.nr = 62) :
    Checks (monAt installed h) e c q := by
  obtain ⟨_, row⟩ := HandlerWalks.killRow_of_site inv site cs nr 0
  refine ⟨by simp [nr, launchNumbers], by simp [nr], by simp [nr], fun _ => ?_, by simp [nr]⟩
  cases row with
  | deadline target _ slept _ => exact ⟨_, target, Or.inl slept⟩
  | cleanup target needed => exact ⟨_, target, Or.inr needed⟩

/-- Any nonreturning edge while the kill, wait, or marker read is carried retains its stage.
This includes reported blocked reads and edges on which a peer task runs. -/
theorem killW_pending_of_silence (source : ReachedSource) (post : PostForkSilent) {h s w d u es task entry st mb j}
    (inv : Invariant installed h s w) (step : Engine.step P s d = .next u es)
    (found : s.external.task? pid1 = some task) (carries : Coverage.Carries task.phase entry)
    (site : siteAt h s = .launch ∧ ¬ Prepare h s) (kind : KCall st entry j)
    (stage : KStage st mb (Pid1Prov.savedIssueContext entry).RIP (Pid1Prov.savedIssueContext entry).get
      (fl (Pid1Prov.savedIssueContext entry)).ZF (fl (Pid1Prov.savedIssueContext entry)).CF j)
    (mem : KMem st s j) (mon : KMon st mb h j)
    (pending : ∀ c, (Edge.mk s d u es).call = some c → c.tid = pid1 → c.result = none) :
    KState (h ++ [⟨s, d, u, es⟩]) u (Pid1Prov.savedIssueContext entry) := by
  have keep : ∀ {keys a r t q}, Coll h keys a r t q → Coll (h ++ [⟨s, d, u, es⟩]) keys a r t q := by
    intro keys a r t q coll
    apply coll.pending
    intro c call pid
    have silent := post inv site step call pid coll.active
    have num := (call_entry call pid found carries).1
    refine ⟨silent, pending c call pid, ?_⟩
    cases kind with
    | kill _ nr => exact Or.inr (kill_pending_checks inv site.1 silent.step (num.trans nr))
    | wait _ nr _ _ => exact Or.inl (by simp [num.trans nr])
    | marker _ nr _ _ _ _ => exact Or.inl (by simp [num.trans nr])
  refine ⟨st, mb, j, stage, ?_, ?_⟩
  · cases kind with
    | kill | wait => trivial
    | marker _ nr slot one _ _ => exact marker_spill_kept source inv step found carries nr slot one mem
  · cases kind with
    | kill | wait =>
      obtain ⟨keys, a, r, t, q, coll, unwaited⟩ := mon
      exact ⟨keys, a, r, t, q, keep coll, unwaited⟩
    | marker =>
      obtain ⟨keys, a, r, t, q, coll, waited, unmarked, empty⟩ := mon
      exact ⟨keys, a, r, t, q, keep coll, waited, unmarked, empty⟩

end ProvableZdr.Gate.Proof.Sub.SealSite.Plain
