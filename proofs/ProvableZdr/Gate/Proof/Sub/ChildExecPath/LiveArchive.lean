import ProvableZdr.Gate.Proof.Sub.ChildExecPath.Archive
import ProvableZdr.Gate.Contracts.Reply.EdgeCut

namespace ProvableZdr.Gate.Proof.Sub.ChildExecPath
open Spec Spec.Gate LinuxUser LinuxUserProofs Extra Extra.ChildTrack CallSetup

/-- Index the source invariant by this occurrence in the walk. This also
preserves the birth's lifetime index when a trace visits the same edge twice. -/
private theorem along {base : List Edge} {tid p start tail j s} (walk : Walk rules tid p start tail (.setup j) s)
    (archive : ∀ {pre x post}, tail = pre ++ x :: post → ∃ w, Invariant installed (base ++ pre) x.before w ∧
      SourceFacts (base ++ pre) x.before ∧ outstandingChild (base ++ pre) = some tid ∧
      ∃ v, Invariant installed ((base ++ pre) ++ [x]) x.after v)
    (Q : Fin 4 → KernelState → Prop) (born : Q 0 start)
    (advance : ∀ {hist w v k n} (e : Edge), Invariant installed hist e.before w → SourceFacts hist e.before →
      Invariant installed (hist ++ [e]) e.after v → outstandingChild hist = some tid → Holds rules tid p (.setup k) e.before → Holds rules tid p (.setup n) e.after →
      Engine.step P e.before e.decision = .next e.after e.events → Changes tid (.setup k) e (.setup n) →
      Q k e.before → Q n e.after) : Q j s := by
  generalize tag : Phase.setup j = ph at walk
  induction walk generalizing j with
  | born held => cases tag; exact born
  | @step xs a b e prev ran change held ih =>
    subst b
    cases a with
    | setup k =>
      obtain ⟨w,inv,src,live,v,after_⟩ := archive (pre := xs) (x := e) (post := []) rfl
      apply advance e inv src after_ live prev.last held ran change
      apply ih _ rfl
      intro pre x post cut
      apply archive (post := post ++ [e])
      simp [cut]
    | reporter k | engine | engineExit | loaderDeath | killed | reporterExit | retired => cases change

end ProvableZdr.Gate.Proof.Sub.ChildExecPath
