import ProvableZdr.Gate.Proof.Sub.KfFields.TaskPhaseDelivery

namespace ProvableZdr.Gate.Proof.Sub.KfFields.TaskPhases
open Spec Spec.Gate LinuxUser LinuxUserProofs KernelFrame

theorem complete {s u : KernelState} {tid es} {r : Syscalls.Result} (peers : Peers tid r.kernel)
    (ready : Files.DeliveryReady r.kernel) (noRestore : ∀ c fp, r.outcome ≠ .restores c fp)
    (empty : r.outcome = .blocked → r.kernel.pendingExecs.isEmpty = true)
    (done_ : Engine.completeSyscall P s tid r = .next u es) : Batch.TaskPhases u := by
  cases out : r.outcome with
  | returns value =>
    simp only [Engine.completeSyscall, out, Rseq.guardTransition] at done_
    split at done_ <;> try contradiction
    -- `completeSyscall`: a returned restart code is one of two gaps.
    split at done_
    · exact absurd done_ LinuxLemmas.gap_ite_ne_next
    cases hit : r.kernel.pendingSyscall? tid with
    | none => simp [hit] at done_
    | some caller =>
      simp only [hit] at done_
      let resumed := Engine.resumeSyscall {s with external := r.kernel} caller
        (Engine.returnFromSyscall caller.entry value)
      have on : resumed.external.current = some tid := caller.selected
      have live : Files.DeliveryReady resumed.external := by
        refine ⟨ready.root, ?_, ready.actions⟩
        change ((r.kernel.setTask tid {caller.task with phase := .user}).task? pid1).map _ = _
        rw [task?_setTask]
        split
        · subst tid
          have was := ready.init
          rw [show r.kernel.task? pid1 = some caller.task from Option.get_mem caller.present] at was
          exact was
        · exact ready.init
      have raw : Rows (some tid) r.kernel := peers.rows (by
        intro t found
        obtain ⟨_, was, ph⟩ := pendingSyscall_lookup caller
        cases Option.some.inj (was.symm.trans found)
        rw [ph]; rfl)
      exact iff_rows.mpr (delivery live on (on ▸ raw.set rfl) done_)
  | executes ip sp =>
    simp only [Engine.completeSyscall, out, Rseq.guardTransition] at done_
    split at done_ <;> try contradiction
    split at done_ <;> try contradiction
    rename_i q a old cur get _
    split at done_ <;> try contradiction
    rename_i good
    have row : r.kernel.task? q = some a := by simpa [KernelData.currentTask?, cur] using get
    have user : a.phase = .user := Procs.user_of_isUser (by simp_all)
    have same : q = tid := by
      apply Classical.byContradiction
      intro away
      have inactive := peers q away a row
      simp [Allowed, user] at inactive
    subst q
    refine iff_rows.mpr (delivery ready cur ?_ done_)
    change Rows r.kernel.current r.kernel
    apply peers.rows
    intro b hit
    cases Option.some.inj (row.symm.trans hit)
    simpa only [user, Allowed] using cur
  | restores ctx fp => exact (noRestore ctx fp out).elim
  | blocked =>
    simp only [Engine.completeSyscall, Rseq.guardTransition, out,
      Std.TreeMap.contains_of_isEmpty (a := tid) (empty out), Bool.false_and, Bool.false_eq_true, ite_false] at done_
    split at done_ <;> try contradiction
    split at done_ <;> try contradiction
    rename_i _ _ _ _ hit
    split at done_ <;> try contradiction
    cases done_
    apply iff_rows.mpr
    apply Rows.phaseFrame (k := r.kernel) (owner := none) _ (Sub.ChildExecPath.PhaseFrame.modify _ tid Rseq.scheduleRefresh (fun _ _ => rfl))
    apply peers.rows
    intro v row
    cases Option.some.inj (hit.symm.trans row)
    trivial
  | exits =>
    simp only [Engine.completeSyscall, out, Rseq.guardTransition] at done_
    split at done_ <;> try contradiction
    split at done_ <;> try contradiction
    rename_i checked
    cases done_
    refine iff_rows.mpr (peers.rows ?_)
    intro t hit
    cases w : t.exitWork with
    | some w => exact allowed_of_exit w
    | none => simp [hit, w] at checked

end ProvableZdr.Gate.Proof.Sub.KfFields.TaskPhases
