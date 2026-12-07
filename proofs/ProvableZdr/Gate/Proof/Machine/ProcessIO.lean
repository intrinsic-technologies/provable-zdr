import ProvableZdr.Gate.Proof.Machine.Fields.ProcsRetryIO

namespace ProvableZdr.Gate.Proof.Procs.TransferCall
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls Walk

/-- Use the same temporary task-table view for the first transfer as for a retry.
A blocked caller is validated with the CPU idle until the engine completes the call. -/
abbrev State (origin : KernelData) (tid : Tid) (child : Option Tid) :=
  Retry.IOState {origin with current := none} tid child

theorem start {k : KernelData} {tid child} (h : HandlerState child k) (current : k.current = some tid)
    (sockets : OnlyVsockSockets k) : State k tid child k :=
  ⟨⟨h.facts.idle, ⟨h.noKvm.files, h.noKvm.vms⟩, ⟨h.ready.root, h.ready.init, h.ready.actions⟩, h.empty⟩,
    fun _ eq => Option.some.inj (eq.symm.trans current), nofun, sockets, .same ⟨h.noKvm.files, h.noKvm.vms⟩, fun _ => rfl⟩

theorem grow {origin k : KernelData} {tid child} (s : State origin tid child k) (id addr n perm kind) :
    State origin tid child (StackGrowth.grow k id addr n perm kind) := by
  apply s.memory
  unfold StackGrowth.grow
  split <;> first | exact .refl _ | exact (MemoryFrame.fresh ..).trans (MemoryFrame.modifySpace ..)

private theorem returnRows {k : KernelData} {child tid} (h : Facts {k with current := none} child)
    (call : KernelData.PendingSyscall k tid) :
    Facts (k.setTask tid {call.task with phase := .user}) child := by
  obtain ⟨lookup, phase, sel⟩ := Contracts.Attempt.ref_task call
  have member : k.tasks.contains tid = true := Std.TreeMap.contains_iff_mem.mpr
    (Std.TreeMap.mem_iff_isSome_getElem?.mpr (Option.isSome_of_eq_some lookup))
  have tasks := h.tasks
  have groups := h.groups
  apply (returned_facts call (h.domain.of_domains (fun _ m => m) (fun _ m => m)) ?_ ?_
    (h.parents.of_processes rfl) (h.leaders.of_tables rfl) h.noNotification
    (h.initParent.of_processes rfl) (h.waits.of_tasks rfl)).toFacts
  · unfold KernelData.tasksValid at tasks ⊢
    simp only [Bool.and_eq_true] at tasks ⊢
    refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, tasks.1.2⟩, tasks.2⟩
    · simpa [sel] using member
    · simp [KernelData.currentTask?, sel, lookup, phase]
    · simp [sel, lookup, phase]
  · unfold KernelData.processesValid at groups ⊢
    simp only [Bool.and_eq_true] at groups ⊢
    refine ⟨⟨⟨groups.1.1.1, groups.1.1.2⟩, ?_⟩, groups.2⟩
    change k.notifyingChild.all _ = true
    rw [show k.notifyingChild = none from h.noNotification]; rfl

theorem complete {s u : KernelState} {origin : KernelData} {child tid r es}
    (h : State origin tid child r.kernel) (normal : NoRestore r.outcome)
    (done_ : Engine.completeSyscall P s tid r = .next u es) : Facts u.external child := by
  have idle : Facts {r.kernel with current := none} child := h.handler.facts
  cases out : r.outcome with
  | returns value =>
    exact complete_returning_of_rows (returnRows idle) h.handler.empty
      ⟨h.handler.ready.root, h.handler.ready.init, h.handler.ready.actions⟩ out done_
  | blocked => exact complete_blocked idle out done_
  | exits =>
    obtain ⟨eq, _, off⟩ := completeSyscall_exits out done_
    rw [eq] at off ⊢
    simpa only [← off] using idle
  | restores ctx fp => exact (normal.1 _ _ out).elim
  | executes entry stack => exact (normal.2 _ _ out).elim

/-- A returning handler releases unreferenced driver objects. There are none in
the transfer state, including after a file-offset change or pipe notification. -/
theorem dispatch {origin k : KernelData} {tid child nr raw answers cpu r handler}
    (which : catalog.lookup nr = some handler)
    (keep : ∀ {out mid}, (handler raw).run ⟨k, answers, [], none, cpu⟩ = .ok (out, mid) →
      State origin tid child mid.kernel)
    (ran : Syscalls.execute k nr raw answers cpu = .ok r) : State origin tid child r.kernel := by
  unfold Syscalls.execute at ran
  rw [which] at ran
  obtain ⟨last, whole, kernel⟩ := runOutcome_ok ran
  rw [kernel]
  unfold withDriverReleaseOnReturn at whole
  obtain ⟨out, mid, first, tail⟩ := run_bind_ok whole
  have h := keep first
  cases out <;> try (have eq : mid = last := (Prod.mk.inj (Except.ok.inj tail)).2; exact eq ▸ h)
  rename_i value
  change (getCurrentTask >>= fun t => Driver.releaseUnheld t.space >>= fun _ =>
    pure (Outcome.returns value)).run mid = .ok (r.outcome, last) at tail
  obtain ⟨task, c, got, afterGet⟩ := run_bind_ok (a := getCurrentTask) tail
  rw [(run_getCurrentTask got).1] at afterGet
  obtain ⟨_, c', release, afterRelease⟩ := run_bind_ok (a := Driver.releaseUnheld task.space) afterGet
  have free : VM.NoKvm mid.kernel := ⟨h.handler.noKvm.files, h.handler.noKvm.vms⟩
  change Kvm.releaseUnheld task.space _ = .ok (_, _) at release
  rw [VM.releaseUnheld_run_of_allKvmReferenced _ _ free.allKvmReferenced] at release
  obtain ⟨rfl, same⟩ := Prod.mk.inj (Except.ok.inj release)
  rw [← same] at afterRelease
  obtain ⟨_, eq⟩ := Prod.mk.inj (Except.ok.inj afterRelease)
  exact eq ▸ h

end ProvableZdr.Gate.Proof.Procs.TransferCall
