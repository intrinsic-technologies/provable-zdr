import ProvableZdr.Gate.Proof.Machine.Fields.MasksRows
import ProvableZdr.Gate.Proof.Machine.ScheduleRows
import ProvableZdr.Gate.Proof.Machine.Fields.ProcsRetrySend

namespace ProvableZdr.Gate.Proof.MaskSteps
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls LinuxUserProofs Walk

private abbrev asState (k : KernelData) : KernelState := {(default : KernelState) with external := k}

theorem Rows.setter {k u : KernelData} (m : Rows k) (f : SetterFrame k u) : Rows u := by
  have old := m.fields (s := asState k)
  apply Rows.of_fields (s := asState u)
  exact ⟨sigkill_mask_of_signal_view (s := asState k) (u := asState u) old.1 f.tasks,
    f.weak.activeSigkillQueuedDying (s := asState k) (u := asState u) old.2⟩

theorem Rows.scheduled {k u : KernelData} (m : Rows k) (f : ScheduleRows.Kept k u) : Rows u := by
  have old := m.fields (s := asState k)
  apply Rows.of_fields (s := asState u)
  exact ⟨f.unblocked (s := asState k) (u := asState u) old.1,
    f.queues.queued_dying (s := asState k) (u := asState u) old.2⟩

theorem Rows.set {k : KernelData} (h : Rows k) {tid t} (found : k.task? tid = some t)
    (new : Task) (each : TaskStep t new) : Rows (k.setTask tid new) := by
  apply h.taskSteps (u := k.setTask tid new) rfl
  intro id b row
  rw [task?_setTask] at row
  split at row
  · subst id; cases row; exact ⟨t, found, each⟩
  · exact ⟨b,row,.refl b⟩

abbrev Masked {α : Type} (act : SysM α) := Files.WriteActions.KernelKeeps Rows act
abbrev ReadyRows (k : KernelData) := Rows k ∧ Files.DeliveryReady k
abbrev Safe {α : Type} (act : SysM α) := Files.WriteActions.KernelKeeps ReadyRows act

namespace Safe
theorem read {α : Type} {act : SysM α} (reads : Reads act) : Safe act := fun h ran => reads ran ▸ h

theorem loop {α β : Type} (xs : List α) (z : β) (f : α → β → SysM (ForInStep β))
    (each : ∀ x a, Safe (f x a)) : Safe (forIn xs z f) := by
  induction xs generalizing z with
  | nil => exact Files.WriteActions.KernelKeeps.ret (base := ReadyRows) z
  | cons x xs ih =>
    rw [List.forIn_cons]
    apply Files.WriteActions.KernelKeeps.seq (base := ReadyRows) (each x z)
    rintro (_ | _) <;> first | exact Files.WriteActions.KernelKeeps.ret _ | exact ih _
theorem range {β : Type} (r : Std.Legacy.Range) (z : β) (f : Nat → β → SysM (ForInStep β))
    (each : ∀ i a, Safe (f i a)) : Safe (forIn r z f) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']; exact loop _ z f each

theorem block (w : Wait) : Safe (Syscalls.block w) := by
  intro c last out h ran
  obtain ⟨_, id, t, e, selected, found, phase, eq⟩ := Contracts.Attempt.block_run_frame ran
  rw [eq]
  refine ⟨h.1.set found _ ?_, ⟨h.2.root, ?_, h.2.actions⟩⟩
  · exact ⟨(fun x => x), (fun _ => by simp [Task.exitWork, phase]), (fun _ _ mem _ => mem)⟩
  · rw [task?_setTask]; split
    · subst id; have init := h.2.init; rw [found] at init; exact init
    · exact h.2.init

private theorem fatal {c last : Context} {pid status value} (ready : Files.DeliveryReady c.kernel)
    (m : Rows c.kernel) (ran : (Exit.fatal pid status).run c = .ok (value,last)) : Rows last.kernel := by
  by_cases init : pid = .namespaceInit
  · subst pid
    unfold Exit.fatal at ran
    simp only [StateT.run_bind, StateT.run_get, pure_bind, Files.check_init_exit_eq, ready.root] at ran
    contradiction
  have ok : pid.requireNotGlobalInit c.kernel.hostFacts.nestedPidNamespace = .ok () := by simp [ProcessId.requireNotGlobalInit,init]
  cases group : c.kernel.process? pid with
  | none =>
    unfold Exit.fatal at ran
    simp only [StateT.run_bind, StateT.run_get, pure_bind, Files.check_init_exit_eq, ok, liftRequire,
      StateT.run_pure, Files.commit_group_eq, group] at ran
    contradiction
  | some proc =>
    obtain ⟨t, hit, identity⟩ := Option.map_eq_some_iff.mp ready.init
    have peer := ChildKept.fewer_threads hit (fun eq => init (eq.symm.trans identity))
    rw [fatal_run_with_peer status group (Nat.ne_of_lt peer) ok] at ran
    cases ran
    exact m.scheduled (ScheduleRows.group_exit ..)

theorem signal (target : Tid) (receiver : Task) : Safe (Tkill.send target receiver Signal.SIGPIPE Signal.SI_USER) := by
  intro c last out h ran
  have ready := ((Walk.Ends.signal h.2 target receiver Signal.SIGPIPE Signal.SI_USER (.refl _) ran).1).ready h.2
  refine ⟨?_,ready⟩
  unfold Tkill.send at ran
  obtain ⟨delivery, mid, prep, tail⟩ := run_bind_ok ran
  have eq := io_prepare_kernel (Or.inl rfl) target receiver Signal.SI_USER c mid delivery prep
  have m : Rows mid.kernel := eq.symm ▸ h.1
  cases delivery with
  | dropped result => cases tail; exact m
  | queued info =>
    obtain ⟨_, next, queued, done_⟩ := run_bind_ok tail
    cases done_; cases queued
    apply m.modify target
    intro t _
    refine ⟨id, id, ?_⟩
    intro _ i mem number
    rcases List.mem_append.mp mem with prev | one
    · exact prev
    · obtain rfl := List.mem_singleton.mp one
      exact (show Signal.SIGPIPE ≠ Signal.SIGKILL by decide) ((prepare_queued_number prep).symm.trans number) |>.elim
  | fatal =>
    obtain ⟨caller, next, read, body⟩ := run_bind_ok tail
    obtain ⟨rfl, _⟩ := run_getCurrentTask read
    exact fatal (eq.symm ▸ h.2) m body
end Safe

macro "mask_walk" : tactic => `(tactic| (try dsimp only) <;> first
  | with_reducible exact Safe.read Walk.Reads.getState
  | with_reducible exact Safe.read Walk.Reads.task
  | with_reducible exact Safe.read Walk.Reads.answer
  | with_reducible apply Files.WriteActions.KernelKeeps.ret
  | with_reducible apply Files.WriteActions.KernelKeeps.stop
  | with_reducible apply Files.WriteActions.KernelKeeps.branch
  | with_reducible refine Files.WriteActions.KernelKeeps.seq ?_ (fun _ => ?_)
  | with_reducible refine Safe.loop _ _ _ (fun _ _ => ?_)
  | with_reducible refine Safe.range _ _ _ (fun _ _ => ?_)
  | split)

end ProvableZdr.Gate.Proof.MaskSteps
