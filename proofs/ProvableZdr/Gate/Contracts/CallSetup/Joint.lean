import ProvableZdr.Gate.Proof.SoloAtCall
import ProvableZdr.Gate.Proof.CryptoReturn

namespace ProvableZdr.Gate.Proof.CallSetup
open Spec Spec.Gate LinuxUser CryptoBridge

/-- In the child-free portion of the dispatcher, every accepted non-run
decision preserves the entire user CPU, its address space and backing. -/
theorem dispatcher_solo {h w s} (ep : Endpoint installed h s w)
    (selected : Control.selected s) (outside : ¬ ChildWindow s.RIP.toNat) : Solo pid1 s := by
  have domain : ProcessDomain s.external none := by
    cases child : outstandingChild h with
    | none => exact child ▸ ep.refined.lifetime.domain
    | some tid => exact (outside (ep.refined.lifetime.parent tid child selected.1 selected.2)).elim
  obtain ⟨t, found, user⟩ := (Option.any_eq_true _ _).mp selected.2
  exact ⟨selected.1, ⟨t,found,by cases p : t.phase <;> simp_all [Task.Phase.isUser]⟩,
    domain.onlyTask, domain.noExternalZombie ep.pid1Process⟩

private theorem same_trans {s t u} (st : SameProcessView s t) (tu : SameProcessView t u) :
    SameProcessView s u := by
  refine ⟨?_, tu.current.trans st.current, tu.tasks.trans st.tasks,
    tu.processes.trans st.processes, tu.spaces.trans st.spaces, tu.backing.trans st.backing⟩
  calc u = {t with external := u.external} := tu.cpu
       _ = {s with external := u.external} := (congrArg (fun x : KernelState => {x with external := u.external}) st.cpu)

abbrev DispatcherPath := CryptoBridge.Edges pid1 (fun _ _ _ => True)

/-- Collapse any number of intervening scheduler, network and timer decisions
in a concrete accepted prefix. The earlier user instruction still determines
the register and descriptor memory seen at the end. -/
theorem intervening {s steps t} (path : DispatcherPath s steps t) (solo : Solo pid1 s)
    (quiet : ∀ e ∈ steps, ∀ i, e.decision ≠ .run i) : SameProcessView s t := by
  induction path with
  | nil => exact .refl _
  | cons step _ tail ih =>
    obtain view | dead := solo.interleaving (fun _ _ => False) (fun i eq => (quiet _ List.mem_cons_self i eq).elim) step
    · exact same_trans view (ih (view.solo solo) (fun e h => quiet e (List.mem_cons_of_mem _ h)))
    · contradiction

/-- Recover the concrete engine edge and its remaining path from any indexed
decomposition of a reached history. -/
theorem last_segment {pre post : List Edge} {e : Edge} {t}
    (reach : Reached installed (pre ++ e :: post) t) :
    Engine.step P e.before e.decision = .next e.after e.events ∧ DispatcherPath e.after post t := by
  have fromBoot {h s} (r : Reached installed h s) : ∃ initial, DispatcherPath initial h s := by
    induction r with
    | boot => exact ⟨_, .nil⟩
    | snoc _ step ih =>
      obtain ⟨initial, path⟩ := ih
      exact ⟨initial, acceptedEdges_snoc path step⟩
  obtain ⟨initial, path⟩ := fromBoot reach
  clear reach
  induction pre generalizing initial with
  | nil => cases path with | cons step _ tail => exact ⟨step, tail⟩
  | cons _ _ ih => cases path with | cons _ _ tail => exact ih _ tail

end ProvableZdr.Gate.Proof.CallSetup
