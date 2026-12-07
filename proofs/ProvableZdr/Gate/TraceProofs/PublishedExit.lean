import ProvableZdr.Gate.Proof.FaithfulFacts

/-! Recover real exit events from the collected attempt and its observed wait status. -/
namespace ProvableZdr.Gate.FrameProofs
open ProvableZdr.Spec ProvableZdr.Spec.Gate
open LinuxUser ProvableZdr.Gate.Proof

/-- A child instruction executed in the committed /engine image. This observation
distinguishes a later fatal signal from the loader dying before user entry. -/
def RanEngine (tid : Tid) (edges : List Edge) : Prop :=
  ∃ edge ∈ edges, ∃ inputs, edge.decision = .run inputs ∧ edge.actor = some tid ∧
    (edge.before.external.currentSpace?.bind (·.executable)) = some 4

theorem projected_edges_in_attempt {tr q run} (projected : childProjection tr q = some run) :
    run.steps ⊆ attemptEdges tr q := by
  let es := attemptEdges tr q
  have cutoff (tid : Tid) : ((deadlinePrefix tid es).getD es) ⊆ es := by
    cases cut : deadlinePrefix tid es with
    | none => exact List.Subset.refl _
    | some beforeKill =>
      change beforeKill ⊆ es
      rw [(deadlinePrefix_cut cut).1]
      exact fun _ mem => List.mem_of_mem_take mem
  unfold childProjection at projected
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at projected
  obtain ⟨tid,_,source,_,sink,_,eq⟩ := projected
  generalize tail : List.dropWhile _ _ = kept at eq
  cases kept with
  | nil =>
    simp only [Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at eq
    obtain ⟨_,_,rfl⟩ := eq
    exact List.nil_subset _
  | cons first rest =>
    obtain rfl := Option.some.inj eq
    intro edge mem
    apply cutoff tid
    apply List.dropWhile_subset (fun x => !executed x tid)
    rw [tail]
    exact List.mem_cons_of_mem _ (List.mem_filter.mp mem).1

theorem RanEngine.excludesLoaderDeath {tr q run} (projection : childProjection tr q = some run)
    (child : q.child = some run.tid) (ran : RanEngine run.tid run.steps) : ¬ LoaderDeathFor tr q := by
  obtain ⟨edge,mem,inputs,decision,actor,image⟩ := ran
  have included := projected_edges_in_attempt projection mem
  intro death
  unfold LoaderDeathFor loaderDeathObserved at death
  simp only [child] at death
  cases wait : q.waited with
  | none => simp [wait] at death
  | some st =>
    simp only [wait,Id.run] at death
    have quiet := List.all_eq_true.mp (Bool.and_eq_true_iff.mp death).2 edge included
    simp [decision,actor,image] at quiet

theorem childExit_in_events {tid : Tid} {edges : List Edge} {status : ExitStatus} (reported : status ∈ edges.flatMap (childExits tid)) :
    Event.exit tid.toProcessId status ∈ edges.flatMap Edge.events := by
  obtain ⟨edge,inside,found⟩ := List.mem_flatMap.mp reported
  change status ∈ edge.events.filterMap (fun ev => match ev with
    | .exit pid st => if pid == tid.toProcessId then some st else none | _ => none) at found
  obtain ⟨ev,mem,reported⟩ := List.mem_filterMap.mp found
  cases ev <;> try contradiction
  rename_i pid code
  change (if pid == tid.toProcessId then some code else none) = some status at reported
  by_cases same : pid = tid.toProcessId
  · subst pid
    cases Option.some.inj (by simpa only [BEq.rfl,ite_true] using reported : some code = some status)
    exact List.mem_flatMap.mpr ⟨edge,inside,mem⟩
  · simp [same] at reported

/-- Use the wait4 observation at the exact completed attempt. The child instruction that
caused a delayed exit also discharges the loader-survival side condition of natural wait. -/
theorem published_exit_of_wait {tr q run} {st : UInt32}
    (projection : childProjection tr q = some run) (child : q.child = some run.tid)
    (waited : ¬ LoaderDeathFor tr q →
      if st.toNat % 128 = 0 then .exited (UInt8.ofNat (st.toNat / 256)).toNat ∈ run.steps.flatMap (childExits run.tid)
      else ∃ core, .killed (st.toNat % 128) core ∈ run.steps.flatMap (childExits run.tid))
    (ran : RanEngine run.tid run.steps) :
    ∃ code, .exit run.tid.toProcessId code ∈ run.steps.flatMap Edge.events := by
  have published := waited (ran.excludesLoaderDeath projection child)
  split at published
  · exact ⟨_,childExit_in_events published⟩
  · obtain ⟨_,status⟩ := published
    exact ⟨_,childExit_in_events status⟩

end ProvableZdr.Gate.FrameProofs
