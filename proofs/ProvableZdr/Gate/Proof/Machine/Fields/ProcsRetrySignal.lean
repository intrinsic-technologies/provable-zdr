import ProvableZdr.Gate.Proof.Machine.Fields.ProcsRetryIO
import ProvableZdr.Gate.Proof.MachineProcsGroupExit
import ProvableZdr.Gate.Proof.Machine.ChildTransfers

namespace ProvableZdr.Gate.Proof.Procs.Retry
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls LinuxUserProofs Walk

/-- Group exit preserves each task key. Its backwards phase relation permits
restoring the scheduler selection even when PID 1 has a pending syscall. -/
private theorem restore_facts {k u : KernelData} {sel child}
    (old : Facts {k with current := sel} child) (post : Facts u child)
    (empty : k.pendingExecs.isEmpty = true) (st : Staged k u) (calls : ChildReplied k u) : Facts {u with current := sel} child := by
  let v := {u with current := sel}
  refine ⟨post.domain.of_domains (u := v) (fun _ m => m) (fun _ m => m), ?_, ?_, ?_,
    post.parents.of_processes rfl, post.leaders.of_tables rfl, post.noNotification,
    post.initParent.of_processes rfl, post.waits.of_tasks rfl⟩
  · have prior := old.tasks
    have valid := post.tasks
    unfold KernelData.tasksValid at prior valid ⊢
    simp only [Bool.and_eq_true] at prior valid ⊢
    refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, valid.1.2⟩, valid.2⟩
    · change sel.all _ = true
      cases sel with
      | none => rfl
      | some id =>
        have member : k.tasks.contains id = true := prior.1.1.1.1
        change u.tasks.contains id = true
        rw [Std.TreeMap.contains_iff_mem, Std.TreeMap.mem_iff_isSome_getElem?] at member ⊢
        have eq := congrArg Option.isSome (st.taskProc id)
        simp only [Option.isSome_map] at eq
        exact eq.trans member
    · change (sel.bind u.task?).all _ = true
      cases sel with
      | none => rfl
      | some id =>
        cases row : u.task? id with
        | none => simp [row]
        | some t =>
          obtain ⟨p, hit, rel⟩ := st.rows id t row
          cases phase : t.phase <;> simp [row, phase]
          rename_i entry wait
          obtain ⟨e, ph⟩ := rel.blocked entry wait phase
          exact (blocked_off_current old.tasks hit ph rfl).elim
    · cases sel with
      | none => rfl
      | some id =>
        change (u.task? id).all _ = true
        cases row : u.task? id with
        | none => rfl
        | some t =>
          obtain ⟨p, hit, rel⟩ := st.rows id t row
          have notExec : t.phase ≠ .exec := fun ex => old.noExec_of_empty empty hit (rel.exec ex)
          simp [notExec]
  · have valid := post.groups
    unfold KernelData.processesValid at valid ⊢
    simp only [Bool.and_eq_true] at valid ⊢
    refine ⟨⟨⟨valid.1.1.1,valid.1.1.2⟩,?_⟩,valid.2⟩
    change u.notifyingChild.all _ = true
    rw [post.noNotification]; rfl
  · intro c _ number
    have hit : u.task? pid1 = some c.task := Option.get_mem c.present
    have saved : c.task.phase.syscallEntry? = some c.entry := Option.get_mem c.pending
    have phase : c.task.phase = .syscall c.entry := by
      cases ph : c.task.phase <;> simp_all [Task.Phase.syscallEntry?]
    obtain ⟨t, row, _, _, transfer, _⟩ := calls.tasks pid1 _ hit
    obtain ⟨call, found, _, eq⟩ := pendingSyscall?_of (k := {k with current := sel})
      c.selected row (transfer c.entry phase).1
    apply (old.fork call found (eq ▸ number)).of_domains
    · intro id mem
      obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp (Std.TreeMap.mem_iff_isSome_getElem?.mp mem)
      obtain ⟨p, was, _⟩ := st.rows id _ ht
      exact Std.TreeMap.mem_iff_isSome_getElem?.mpr (Option.isSome_of_eq_some was)
    · intro id mem
      obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp (Std.TreeMap.mem_iff_isSome_getElem?.mp mem)
      obtain ⟨p, was, _⟩ := st.records id _ ht
      exact Std.TreeMap.mem_iff_isSome_getElem?.mpr (Option.isSome_of_eq_some was)

private theorem fatal {ctx last : Context} {origin tid child caller status value}
    (h : IOState origin tid child ctx.kernel) (hit : ctx.kernel.currentTask? = some caller)
    (ready : Files.DeliveryReady last.kernel) (calls : ChildReplied ctx.kernel last.kernel)
    (ran : (Exit.fatal caller.process status).run ctx = .ok (value,last)) :
    IOState origin tid child last.kernel := by
  obtain ⟨init, initRow, identity⟩ := Option.map_eq_some_iff.mp h.handler.ready.init
  have root : ctx.kernel.hostFacts.nestedPidNamespace = .known false := h.handler.ready.root
  have fr := Files.fatal_with_init root ⟨init, initRow, identity⟩ ran
  by_cases same : caller.process = .namespaceInit
  · rw [same] at ran
    unfold Exit.fatal at ran
    simp only [StateT.run_bind, StateT.run_get, pure_bind, Files.check_init_exit_eq, root] at ran
    contradiction
  have permitted : caller.process.requireNotGlobalInit ctx.kernel.hostFacts.nestedPidNamespace = .ok () := by
    simp [ProcessId.requireNotGlobalInit, same]
  obtain ⟨id, _, row⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨proc, group⟩ := row_process h.handler.facts.tasks row
  have peer := ChildKept.fewer_threads initRow (fun eq => same (eq.symm.trans identity))
  rw [fatal_run_with_peer status group (Nat.ne_of_lt peer) permitted] at ran
  cases ran
  let k := ctx.kernel
  let u := VM.startGroupExitMembers k caller.process proc status (k.threadsInOrder caller.process)
  have snap : ∀ pair ∈ k.threadsInOrder caller.process, k.task? pair.1 = some pair.2 ∧ pair.2.phase ≠ .exec := by
    intro pair mem
    obtain ⟨listed, _⟩ := List.mem_filter.mp (List.mem_mergeSort.mp mem)
    have hr : k.task? pair.1 = some pair.2 := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp listed
    exact ⟨hr, h.handler.facts.noExec_of_empty h.handler.empty hr⟩
  have initial := Staged.refl h.handler.facts.tasks
  have base : Staged k k := ⟨initial.rows, initial.taskProc, initial.execKept, initial.records, initial.present, rfl⟩
  have staged : Staged k u :=
    (privconst% ProvableZdr.Gate.Proof.MachineProcsGroupExit ProvableZdr.Gate.Proof.Procs.Staged.start_group)
      base _ _ _ _ snap
  have post : Facts u child := Facts.groupExitFromIdle (k := k) h.handler.facts.idle _ _ _ _ snap
    (fun _ _ was _ => h.handler.facts.noExec_of_empty h.handler.empty was)
  have files : u.openFiles = k.openFiles := congrArg (fun x => x.2.2.2.2.1) staged.rest
  have kvm : u.drivers.kvm = k.drivers.kvm := congrArg (fun x => x.2.2.2.2.2.1) staged.rest
  have noKvm : VM.NoKvm u := ⟨fun id f found => h.descriptors.free.files id f (files ▸ found),
    by change u.drivers.kvm.vms.toList = []; rw [kvm]; exact h.descriptors.free.vms⟩
  have desc := h.descriptors.scheduleRows (ScheduleRows.group_exit k caller.process proc status _) noKvm
  refine ⟨⟨restore_facts h.handler.facts post h.handler.empty staged calls, ⟨noKvm.files, noKvm.vms⟩,
    ⟨ready.root, ready.init, ready.actions⟩, ?_⟩, ?_, h.off, ?_, desc, ?_⟩
  · change u.pendingExecs.isEmpty = true
    rw [groupExit_execs, Std.TreeMap.isEmpty_filter_iff]
    exact fun q mem => (Std.TreeMap.isEmpty_iff_forall_not_mem.mp h.handler.empty q mem).elim
  · intro q sel; cases sel
  · have net : u.sockets = k.sockets := fr.sockets
    intro id sock found
    apply h.sockets id sock
    change k.sockets.socket? id = some sock
    rw [← net]; exact found
  · exact fun id => (congrArg (pipeAt · id) files).trans (h.pipeKinds id)

theorem Keeps.signal {origin tid child} (target : Tid) (receiver : Task) :
    Keeps origin tid child (Tkill.send target receiver Signal.SIGPIPE Signal.SI_USER) := by
  intro ctx last out h ran
  have safe : Files.DeliveryReady ctx.kernel := ⟨h.handler.ready.root, h.handler.ready.init, h.handler.ready.actions⟩
  have handled := (Walk.Ends.signal safe target receiver Signal.SIGPIPE Signal.SI_USER (.refl _) ran).1
  have ready := handled.ready safe
  unfold Tkill.send at ran
  obtain ⟨delivery, mid, prep, tail⟩ := run_bind_ok ran
  have eq := io_prepare_kernel (Or.inl rfl) target receiver Signal.SI_USER ctx mid delivery prep
  have atMid : IOState origin tid child mid.kernel := eq.symm ▸ h
  cases delivery with
  | dropped result => cases tail; exact atMid
  | queued info =>
    obtain ⟨_, next, queued, done_⟩ := run_bind_ok tail
    cases done_; cases queued
    exact ⟨⟨atMid.handler.facts.modifyTask_view target _ (fun _ _ => rfl) (fun _ _ => .inr rfl),
      ⟨atMid.handler.noKvm.files, atMid.handler.noKvm.vms⟩, ⟨ready.root, ready.init, ready.actions⟩,
      atMid.handler.empty⟩, atMid.current, atMid.off, atMid.sockets,
      atMid.descriptors.modifyTask target (fun t => {t with pendingSignals := t.pendingSignals ++ [info]}) (fun _ => rfl), atMid.pipeKinds⟩
  | fatal =>
    obtain ⟨caller, next, read, body⟩ := run_bind_ok tail
    obtain ⟨rfl, hit⟩ := run_getCurrentTask read
    exact fatal atMid hit ready (eq.symm ▸ handled.replied) body

end ProvableZdr.Gate.Proof.Procs.Retry
