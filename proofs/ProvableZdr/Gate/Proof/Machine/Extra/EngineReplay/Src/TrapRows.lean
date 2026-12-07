import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.ExitReply

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserProofs LinuxUserProofs.EngineProjection Extra.ChildTrack

set_option quotPrecheck false in
local notation "Delivery" => privconst% ProvableZdr.Spec.Gate.Projection ProvableZdr.Spec.Gate.deliveredKill

/-- A fatal instruction of the current child: no live engine row after it and no kill delivery
retain the engine replay, given the current record's walk. -/
theorem trapRowsStep (frame : SourceImageFrame) {h s w input u es tid t}
    (inv : Invariant installed h s w) (src : SourceFacts h s) (current : s.external.current = some tid)
    (child : tid ≠ pid1) (found : s.external.task? tid = some t)
    (step : Engine.step P s (.run input) = .next u es)
    (gone : ∀ t', u.external.task? tid = some t' → t'.exitWork ≠ none)
    (noDelivery : Delivery tid ⟨s,.run input,u,es⟩ = false)
    (walk : ∀ {i q run joint b req weights loaded past solo}, Recorded h i q run joint → Current h i q run.tid →
      runqLaunch gateElf b req weights run loaded → run.tid = tid →
      ProjectionPrefix run joint loaded run.steps past solo → NextSource run past s solo →
      ∃ past' next,
        ProjectionPrefix {run with steps := run.steps ++ [⟨s,.run input,u,es⟩]} joint loaded
          (run.steps ++ [⟨s,.run input,u,es⟩]) past' next ∧
        NextSource {run with steps := run.steps ++ [⟨s,.run input,u,es⟩]} past' u next) :
    EngineReplay (h ++ [⟨s,.run input,u,es⟩]) u := by
  have held := src.extra.replay
  have mi := src.machine
  obtain ⟨_,facts⟩ := mi.procs
  have windows := Launch.strictWindowInv_monAt installed h (fun k hk => Launch.send82Quiet_of_invariant inv k (Nat.le_of_lt hk))
  have act : actor s (.run input) = some tid := by simp [actor,current]
  have calls (c : Call) (hc : (Edge.mk s (.run input) u es).call = some c) : c.tid ≠ pid1 := by
    have whoCall := call_actor hc
    rw [act] at whoCall
    rw [← Option.some.inj whoCall]
    exact child
  have memTid : tid ∈ s.external.tasks :=
    Std.TreeMap.mem_iff_isSome_getElem?.mpr (Option.isSome_of_eq_some found)
  have outTid : outstandingChild h = some tid :=
    ((inv.endpoint.refined.lifetime.domain.task tid memTid).resolve_left child).symm
  have absentAt (x : Tid) (ne : x ≠ pid1) (other : x ≠ tid) : s.external.task? x = none := by
    cases row : s.external.task? x with
    | none => rfl
    | some _ =>
      have memX : x ∈ s.external.tasks :=
        Std.TreeMap.mem_iff_isSome_getElem?.mpr (Option.isSome_of_eq_some row)
      have hx := (facts.domain.task x memX).resolve_left ne
      have ht := (facts.domain.task tid memTid).resolve_left child
      exact (other (Option.some.inj (hx.trans ht.symm))).elim
  have image (x : Tid) (ne : x ≠ pid1) : ImageStep ⟨s,.run input,u,es⟩ x :=
    frame inv src ne step (fun c n hc parent _ _ => calls c hc parent)
  have noLive (x : Tid) (t' : Task) (ne : x ≠ pid1) (row : u.external.task? x = some t')
      (live : t'.exitWork = none) : False := by
    by_cases same : x = tid
    · subst same
      exact gone t' row live
    · have absent := (image x ne).absent (absentAt x ne same)
      rw [absent] at row
      cases row
  apply retainedRowsStepWith inv held
  · exact observe_rows _ _ (fun i q act idx => (windows.win.open_iff i q idx).mpr act)
      (fun c hc parent => (calls c hc parent).elim)
  · intro x out'
    rw [outstandingChild_snoc,childAfter_other calls] at out'
    exact out'
  · intro x t' i' ne row live _ _
    exact (noLive x t' ne row live).elim
  · intro x t' ne row live _ _
    exact (noLive x t' ne row live).elim
  · intro x ne _ win
    apply ignoredCut win
    · change Option.any _ _ = false
      cases hc : (Edge.mk s (.run input) u es).call with
      | none => rfl
      | some c => simp [calls c hc]
    · by_cases same : x = tid
      · subst same
        exact noDelivery
      · exact noDeliveryOfAbsent (absentAt x ne same)
  · intro x; simp [executed,Id.run] <;> rfl
  · intro x t' ne row live _
    exact (noLive x t' ne row live).elim
  · intro x _ picked
    have same := selected_actor act picked
    subst same
    exact outTid
  · intro i' q' run' joint' b' req' weights' loaded' past' solo' rec' cur' launch' pre' source'
    have sameTid : run'.tid = tid := Option.some.inj (cur'.2.1.symm.trans outTid)
    have current' : s.external.current = some run'.tid := sameTid ▸ current
    have pick : appendSelected run' ⟨s,.run input,u,es⟩ =
        {run' with steps := run'.steps ++ [⟨s,.run input,u,es⟩]} := by
      simp [appendSelected,ChildSink.selected,current']
    rw [pick]
    exact walk rec' cur' launch' sameTid pre' source'

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
