import ProvableZdr.Gate.Proof.Sub.PreExec.ReporterWalk
import ProvableZdr.Gate.Proof.Sub.PreExec.ReporterReply

namespace ProvableZdr.Gate.Proof.Sub.PreExec
open Spec Spec.Gate LinuxUser LinuxUserProofs Extra Extra.ChildTrack ChildExecPath CallSetup
open ReporterStep

abbrev ReporterPredicate := KernelState → Tid → AttemptChannels → Prop

def EntryFor (R : ReporterPredicate) : Prop :=
  ∀ {h s w d u es v tid p j pre f tail}, Invariant installed h s w → SourceFacts h s →
    Invariant installed (h ++ [⟨s,d,u,es⟩]) u v → tid ≠ pid1 → outstandingChild h = some tid →
    h = pre ++ f :: tail → Birth pre f tid p →
    (∀ k ≤ tail.length, outstandingChild ((pre ++ [f]) ++ tail.take k) = some tid) →
    Walk rules tid p f.after tail (.setup j) s → Engine.step P s d = .next u es → Outside u tid ∨ R u tid p

def AdvanceFor (R : ReporterPredicate) : Prop :=
  ∀ {h s w d u es v tid p j n}, R s tid p → Invariant installed h s w → SourceFacts h s →
    Invariant installed (h ++ [⟨s,d,u,es⟩]) u v → tid ≠ pid1 → outstandingChild h = some tid →
    ¬ Outside s tid → Holds rules tid p (.reporter j) s → Holds rules tid p (.reporter n) u →
    Engine.step P s d = .next u es → p.statusFd < 8 → Outside u tid ∨ R u tid p

private theorem archived {R : ReporterPredicate} {tid pre f p tail j s} (walk : Walk rules tid p f.after tail (.reporter j) s)
    (edges : ∀ {xs e rest}, tail = xs ++ e :: rest → ∃ w, Invariant installed ((pre ++ [f]) ++ xs) e.before w ∧
      SourceFacts ((pre ++ [f]) ++ xs) e.before ∧ outstandingChild ((pre ++ [f]) ++ xs) = some tid ∧
      ∃ v, Invariant installed (((pre ++ [f]) ++ xs) ++ [e]) e.after v)
    (live : ∀ k ≤ tail.length, outstandingChild ((pre ++ [f]) ++ tail.take k) = some tid)
    (birth : Birth pre f tid p) (other : tid ≠ pid1) (small : p.statusFd < 8)
    (entry : EntryFor R) (advance : AdvanceFor R) : Outside s tid ∨ R s tid p := by
  generalize tag : Phase.reporter j = ph at walk
  induction walk generalizing j with
  | born => cases tag
  | @step xs a b e prev ran change next ih =>
    subst b
    obtain ⟨_,inv,src,index,_,after_⟩ := edges (xs := xs) (e := e) (rest := []) rfl
    have prefixLive k (le : k ≤ xs.length) : outstandingChild ((pre ++ [f]) ++ xs.take k) = some tid := by
      simpa only [List.take_append_of_le_length le] using live k (by simp; omega)
    by_cases out : Outside e.before tid
    · exact .inl (outside_kept inv src other index ran out)
    cases a with
    | setup k => exact entry inv src after_ other index (by simp) birth prefixLive prev ran
    | reporter k =>
      have prior : Outside e.before tid ∨ R e.before tid p := by
        apply ih _ prefixLive rfl
        intro ys x rest cut
        exact edges (rest := rest ++ [e]) (by simp [cut])
      exact advance (prior.resolve_left out) inv src after_ other index out prev.last next ran small
    | engine | engineExit | loaderDeath | killed | reporterExit | retired => cases change

theorem reporter_physical_of_induction {R : ReporterPredicate} {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (entry : EntryFor R) (advance : AdvanceFor R)
    (physical : ∀ {s tid p}, R s tid p → ReporterState s tid p) : ReporterPhysical h s := by
  intro tid pre f tail p j other owner gate cut birth live walk _
  obtain ⟨⟨_,prior⟩,origin⟩ := (privconst% ProvableZdr.Gate.Proof.Sub.ChildExecPath.Archive
    ProvableZdr.Gate.Proof.Sub.ChildExecPath.source_at_cut) inv src cut
  have small := (birth.statusFd_bounds prior origin.machine (last_segment (cut ▸ inv.reached)).1).2
  have actual := archived walk (by
    intro xs e rest split
    have at_ : h = ((pre ++ [f]) ++ xs) ++ e :: rest := by simp [cut,split]
    obtain ⟨⟨w,before⟩,facts⟩ := (privconst% ProvableZdr.Gate.Proof.Sub.ChildExecPath.Archive
      ProvableZdr.Gate.Proof.Sub.ChildExecPath.source_at_cut) inv src at_
    exact ⟨w,before,facts,by simpa [split] using live xs.length (by simp [split]),Contracts.Reply.after_edge inv at_⟩)
    live birth other small entry advance
  rcases actual with out | state
  · rcases out owner.task (TaskAt.lookup owner.toTaskAt) with eq | ⟨_,ph⟩
    · exact (gate eq).elim
    · exact (nomatch (Procs.user_of_isUser owner.user).symm.trans ph)
  · have state := physical state
    refine ⟨state.operands.1.memory,state.operands.1.cpu,fun pos => ?_⟩
    have stack := state.operands.1.stack _ (resume_live owner)
    change s.regValue .rsp = setupSp s.RIP.toNat at stack
    exact stack.trans (ite_eq_right (Nat.not_lt.mpr ((by decide : ∀ n ∈ failPcs, 0x401000 ≤ n) _ pos)))

end ProvableZdr.Gate.Proof.Sub.PreExec
