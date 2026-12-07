import ProvableZdr.Gate.Proof.Sub.ChildExec.ReporterEntry
import ProvableZdr.Gate.Proof.Sub.ChildExec.ReporterAdvance
import ProvableZdr.Gate.Proof.Sub.ChildExec.ReporterSaved
import ProvableZdr.Gate.Proof.Sub.ChildExec.SetupHistory

namespace ProvableZdr.Gate.Proof.Sub.ChildExec.ReporterExit
open Spec Spec.Gate LinuxUser LinuxUserProofs Extra Extra.ChildTrack Sub.ChildExecPath Sub.ExecIsolation
open Sub.SealSite.ChildGate CallSetup

private theorem setup_quiet {tid p j status} {e : Edge} (mi : MachineInv e.before) (other : tid ≠ pid1)
    (held : Holds rules tid p (.setup j) e.before) (inside : ¬ Outside e.before tid)
    (step : Engine.step P e.before e.decision = .next e.after e.events)
    (noExec : executed e tid = false) : preExecObservation tid status e = none := by
  have gate : childExecutable e.before tid ≠ some 4 := fun eq => inside (fun _ _ => .inl eq)
  cases seen : e.call with
  | none => simp [preExecObservation,noExec,seen]
  | some c =>
    by_cases child : c.tid = tid
    · have diff : c.nr ≠ 1 := by
        rcases Contracts.Attempt.call_cases seen with ⟨a,d,_⟩ | ⟨a,d⟩
        · obtain ⟨ref,_,num,_⟩ := Contracts.Attempt.call_reply d seen
          subst tid
          have mem := setup_call_numbers mi other held gate ref
          rintro one
          rw [←num,one] at mem
          simp at mem
        · rw [d,child] at step
          exact (setup_no_resume mi held gate step).elim
      simp [preExecObservation,noExec,seen,child,diff,guard]
    · simp [preExecObservation,noExec,seen,child,guard]

private theorem setup_empty {h s w pre f xs tid p k} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (other : tid ≠ pid1) (cut : h = pre ++ f :: xs) (birth : Birth pre f tid p)
    (live : ∀ n ≤ xs.length, outstandingChild ((pre ++ [f]) ++ xs.take n) = some tid)
    (walk : Walk rules tid p f.after xs (.setup k) s) (inside : ¬ Outside s tid)
    (noExec : ∀ e ∈ xs, executed e tid = false) : firstPreExecOutcome tid p.status xs = none := by
  apply setup_history inv src other forkSpill forkEngine cut birth live walk inside
    (fun a _ => (∀ e ∈ a, executed e tid = false) → firstPreExecOutcome tid p.status a = none) (fun _ => rfl) _ noExec
  intro a k _ v e before facts index within _ frame clean held next step earlier off
  rw [quiet_snoc (setup_quiet facts.machine other held within step (off e (by simp)))]
  exact earlier (fun x mem => off x (by simp [mem]))

/-- Along the actual reporter walk, an exit PC requires a previously committed
exec or a successful marker write on this fork's status pipe. -/
theorem archived_positions {h s w pre f xs tid p j} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (other : tid ≠ pid1) (cut : h = pre ++ f :: xs) (birth : Birth pre f tid p)
    (live : ∀ n ≤ xs.length, outstandingChild ((pre ++ [f]) ++ xs.take n) = some tid)
    (walk : Walk rules tid p f.after xs (.reporter j) s) (inside : ¬ Outside s tid)
    (noExec : ∀ e ∈ xs, executed e tid = false) : Positions s tid p.status xs := by
  obtain ⟨⟨_,prior⟩,origin⟩ := (privconst% ProvableZdr.Gate.Proof.Sub.ChildExecPath.Archive
    ProvableZdr.Gate.Proof.Sub.ChildExecPath.source_at_cut) inv src cut
  have small := (birth.statusFd_bounds prior origin.machine (last_segment (cut ▸ inv.reached)).1).2
  clear prior origin
  generalize tag : Phase.reporter j = ph at walk
  induction walk generalizing h w j with
  | born held => cases tag
  | @step a phase to_ e prev ran change held ih =>
    subst to_
    have hist : h = ((pre ++ [f]) ++ a) ++ e :: [] := by simp [cut]
    obtain ⟨⟨_,before⟩,facts⟩ := (privconst% ProvableZdr.Gate.Proof.Sub.ChildExecPath.Archive
      ProvableZdr.Gate.Proof.Sub.ChildExecPath.source_at_cut) inv src hist
    have earlier : ∀ n ≤ a.length, outstandingChild ((pre ++ [f]) ++ a.take n) = some tid := by
      intro n hn
      simpa only [List.take_append_of_le_length hn] using live n (by simp; omega)
    have index := earlier a.length (Nat.le_refl _)
    rw [List.take_length] at index
    have within : ¬ Outside e.before tid := fun out => inside (outsideKept before facts other index ran out)
    have short : (pre ++ [f]) ++ a = pre ++ f :: a := by simp
    have off : ∀ x ∈ a, executed x tid = false := fun x mem => noExec x (by simp [mem])
    cases phase with
    | setup k =>
      have frame := (SetupFrame.along_uninterrupted_of_exec before facts other forkSpill forkEngine
        CompleteNoGrowthProof.execNoGrowth outsideKept short birth earlier prev).resolve_left within
      have empty := setup_empty before facts other short birth earlier prev within off
      have quiet := setup_quiet (status := p.status) facts.machine other prev.last within ran (noExec e (by simp))
      intro r shown
      rw [entry_place before facts other index within inside frame.1 frame.2 prev.last ran shown]
      exact (quiet_snoc quiet).trans empty
    | reporter k =>
      have state := (reporterOutsideOrState before facts other short birth earlier prev).resolve_left within
      exact advance before facts other index within prev.last state small
        (ih before facts short earlier within off (j := k) rfl) ran
    | engine | engineExit | loaderDeath | killed | reporterExit | retired => cases change

end ProvableZdr.Gate.Proof.Sub.ChildExec.ReporterExit
