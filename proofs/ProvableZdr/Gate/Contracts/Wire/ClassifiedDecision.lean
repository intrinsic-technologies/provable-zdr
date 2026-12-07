import ProvableZdr.Gate.Contracts.Wire.Covered

namespace ProvableZdr.Gate.Contracts.Wire
open Spec Spec.Gate Proof LinuxUser

/-- The result type used by Release.GatePost, below the Release import. -/
def WirePost (site : Site) (h : List Edge) (s : KernelState) (w : Cursor) (d : Decision) : Prop :=
  match Engine.step P s d with
  | .next u es =>
    let e := Edge.mk s d u es
    ∃ v, Effect installed h w e v ∧
      (planned installed (h ++ [e]) v = planned installed h w ∨
        ∃ f, planned installed (h ++ [e]) v = planned installed h w ++ [f] ∧ site.output = some f.kind) ∧
      ((installed.nsm.observe e).1 ≠ [] → site = .attest)
  | .reject => True
  | .gap g => g.isEnvironment = true
  | .brokenInvariant _ => False

theorem nonempty_at_wire_site {h s w} (inv : Invariant installed h s w)
    (site : siteAt h s ≠ .boot) : h ≠ [] := by
  intro empty
  cases inv.reached with
  | snoc => simp at empty
  | boot _ loaded =>
    have pc := (boot_machine (img := Img.image) rfl loaded).entry
    unfold siteAt enterSite at site
    rw [pc] at site
    split at site <;> exact site rfl

/-- Evidence for one reached decision at its actual cursor. A quiet accepted
step may restore a parked task or finish another syscall before the wire call. -/
inductive DecisionCoverage (h : List Edge) (s : KernelState) (w : Cursor) (d : Decision)
    (accepted : Edge → Prop) : Prop where
  | covered (source : GateCase.Covered h s d)
  | kernel (classified : match Engine.step P s d with
      | .next u es => accepted ⟨s,d,u,es⟩
      | .reject => True
      | .gap g => g.isEnvironment = true
      | .brokenInvariant _ => False)
  | quiet {u es} (step : Engine.step P s d = .next u es)
      (wire : es.filterMap installed.vsock.output = [])
      (effect : Effect installed h w ⟨s,d,u,es⟩ w)
      (plan : planned installed (h ++ [⟨s,d,u,es⟩]) w = planned installed h w)
      (nsm : (installed.nsm.observe ⟨s,d,u,es⟩).1 = [])

theorem DecisionCoverage.post {h s w d accepted} (site : Site) (inv : Invariant installed h s w)
    (coverage : DecisionCoverage h s w d accepted)
    (next : ∀ u es, let e := Edge.mk s d u es
      Engine.step P s d = .next u es → accepted e →
      ∃ v, Effect installed h w e v ∧
        (planned installed (h ++ [e]) v = planned installed h w ∨
          ∃ f, planned installed (h ++ [e]) v = planned installed h w ++ [f] ∧ site.output = some f.kind) ∧
        (installed.nsm.observe e).1 = []) :
    WirePost site h s w d := by
  cases coverage with
  | covered source => exact GateCase.post_of_quiet site (GateCase.quiet_of_covered inv source)
  | quiet step _ effect plan nsm =>
    unfold WirePost
    rw [step]
    exact ⟨w,effect,.inl plan,fun bad => (bad nsm).elim⟩
  | kernel classified =>
    unfold WirePost
    cases ran : Engine.step P s d <;> rw [ran] at classified
    case next u es =>
      obtain ⟨v,effect,plan,silent⟩ := next u es ran classified
      exact ⟨v,effect,plan,fun bad => (bad silent).elim⟩
    all_goals exact classified

end ProvableZdr.Gate.Contracts.Wire
