import ProvableZdr.Gate.Proof.MachineProcsForkTables
import ProvableZdr.Gate.Proof.Machine.ScheduleRows
import ProvableZdr.Gate.Proof.ProcFrames

namespace ProvableZdr.Gate.Proof.ForkRows
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls

/-- An accepted fork either returned before allocation or inserted the new child
at a key different from PID 1, copying its caller's group dispositions. On lean-x86 an
allocating fork also settles PID 1's row (`forkSettled` clears its `PF_NPROC_EXCEEDED` flag), so
`Frame.tables` keeps PID 1's row up to that flag. -/
inductive Frame (k : KernelData) : KernelData → Prop where
  | unchanged : Frame k k
  | allocated {u : KernelData} {id : Tid} {parent child : Task} {group newGroup : Process}
      (other : id ≠ pid1) (found : k.task? pid1 = some parent)
      (groupFound : k.process? parent.process = some group)
      (resources : u.current = k.current ∧ u.openFiles = k.openFiles ∧ u.drivers.kvm = k.drivers.kvm)
      (rows : Procs.ForkRows k u pid1 id parent child group newGroup) : Frame k u

theorem raw {k : KernelData} {answers cpu value last}
    (selected : k.current = some pid1)
    (ran : Fork.execute.run {kernel := k, answers, cpu} = .ok (value,last)) : Frame k last.kernel := by
  rcases fork_result_bounds _ _ _ ran with err | ⟨lo,hi⟩
  · rw [fork_nonpositive_keeps_kernel selected (Int.le_of_lt err) ran]
    exact .unchanged
  · obtain ⟨rest, packet, fresh⟩ := fork_answer_of_positive selected (by omega) ran
    obtain ⟨parent, entry, group, space, files, fs, caller, pending, proc, vm, table, context, spec⟩ :=
      fork_success_lookups ran
    let n := value.toInt.toNat
    have positive : 1 < n := by dsimp [n]; omega
    have small : n < pidMaxLimit := by dsimp [n]; omega
    obtain ⟨child, g, rows⟩ := Procs.fork_allocation_rows
      (c := {kernel := k, answers, cpu}) selected caller pending proc vm table context spec
      packet positive small fresh ran
    have parentAt : k.task? pid1 = some parent := by simpa only [KernelData.currentTask?, selected,
      Option.bind_some] using caller
    have groupAt : k.process? parent.process = some group := by
      simpa only [KernelData.currentProcess?, caller, Option.bind_some] using proc
    have converted : BitVec.ofNat 64 n = value := by
      change BitVec.ofInt 64 (Int.ofNat value.toInt.toNat) = value
      simp [Int.toNat_of_nonneg (show 0 ≤ value.toInt by omega)]
    have raw : Fork.execute.run {kernel := k, answers := .value n :: rest, cpu} =
        .ok (BitVec.ofNat 64 n, last) := by rw [converted, ← packet]; exact ran
    have resources := (fork_handler_kernel selected caller pending proc vm table context spec
      n positive small fresh rest cpu raw).1
    apply Frame.allocated _ parentAt groupAt resources rows
    intro same
    have : n = 1 := congrArg Tid.val same
    omega

private theorem insert_other {k u : KernelData} {id : Tid} {child : Task}
    (tasks : u.tasks = k.tasks.insert id child) {q : Tid} (diff : id ≠ q) : u.task? q = k.task? q := by
  simp only [KernelData.task?, tasks, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert]
  split
  · rename_i equal
    exact (diff (Std.LawfulEqOrd.eq_of_compare equal)).elim
  · rfl

theorem Frame.tables {k u} (h : Frame k u) : u.current = k.current ∧
    (u.task? pid1).map forkSettled = (k.task? pid1).map forkSettled ∧ u.openFiles = k.openFiles ∧
    u.drivers.kvm = k.drivers.kvm := by
  cases h with
  | unchanged => exact ⟨rfl,rfl,rfl,rfl⟩
  | allocated other _ _ resources rows =>
    refine ⟨resources.1, ?_, resources.2⟩
    rw [rows.task?_owner other]
    cases k.task? pid1 <;> rfl

/-- Every projection of PID 1's row that the flag reset keeps is kept by the fork. -/
theorem Frame.pid1_map {k u} (h : Frame k u) {β : Type} (f : Task → β)
    (keep : ∀ t, f (forkSettled t) = f t) : (u.task? pid1).map f = (k.task? pid1).map f := by
  have same := congrArg (Option.map f) h.tables.2.1
  simpa only [Option.map_map, Function.comp_def, keep] using same

/-- PID 1's row after the fork comes from its row before, up to the flag reset. -/
theorem Frame.pid1_of {k u} (h : Frame k u) {t : Task} (found : u.task? pid1 = some t) :
    ∃ t0, k.task? pid1 = some t0 ∧ forkSettled t = forkSettled t0 := by
  have same := h.tables.2.1
  rw [found] at same
  cases old : k.task? pid1 with
  | none => rw [old] at same; cases same
  | some t0 => rw [old] at same; exact ⟨t0, rfl, Option.some.inj same⟩

/-- PID 1's row before the fork has a successor row, equal up to the flag reset. -/
theorem Frame.pid1_to {k u} (h : Frame k u) {t0 : Task} (found : k.task? pid1 = some t0) :
    ∃ t, u.task? pid1 = some t ∧ forkSettled t = forkSettled t0 := by
  have same := h.tables.2.1
  rw [found] at same
  cases now : u.task? pid1 with
  | none => rw [now] at same; cases same
  | some t => rw [now] at same; exact ⟨t, rfl, Option.some.inj same⟩

theorem Frame.initGroup {k u} (h : Frame k u) : u.process? .namespaceInit = k.process? .namespaceInit := by
  cases h with
  | unchanged => rfl
  | allocated other _ _ _ rows =>
    simp only [KernelData.process?, rows.groups, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert]
    split
    · rename_i equal
      exact (other (congrArg ProcessId.leaderTid (Std.LawfulEqOrd.eq_of_compare equal))).elim
    · rfl

/-- When PID 1's `PF_NPROC_EXCEEDED` flag is already clear, the fork keeps PID 1's row exactly. -/
theorem Frame.pid1_clear {k u} (h : Frame k u)
    (clear : ∀ t, k.task? pid1 = some t → t.credentials.processLimitFlag = .clear) :
    u.task? pid1 = k.task? pid1 := by
  cases h with
  | unchanged => rfl
  | allocated other _ _ _ rows =>
    rw [rows.task?_owner other]
    cases found : k.task? pid1 with
    | none => rfl
    | some t =>
      have flag := clear t found
      show some (forkSettled t) = some t
      unfold forkSettled
      rw [← flag]
      try rfl

theorem Frame.ready {k u} (frame : Frame k u) (old : Files.DeliveryReady k) : Files.DeliveryReady u := by
  have init := frame.pid1_map Task.process (fun _ => rfl)
  cases frame with
  | unchanged => exact old
  | allocated _ _ groupFound _ rows =>
    refine ⟨by rw [rows.host]; exact old.root, by rw [init]; exact old.init, ?_⟩
    intro id p got sig
    simp only [KernelData.process?, rows.groups, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert] at got
    split at got
    · cases got
      simpa only [Process.action, rows.actions] using old.actions _ _ groupFound sig
    · exact old.actions id p got sig

theorem Frame.filters {k u} (frame : Frame k u)
    (old : ∀ id t, k.task? id = some t → t.seccompFilters = []) :
    ∀ id t, u.task? id = some t → t.seccompFilters = [] := by
  cases frame with
  | unchanged => exact old
  | allocated _ found _ _ rows =>
    intro id t got
    rw [rows.task?_eq] at got
    split at got
    · cases got
      exact rows.filters.trans (old _ _ found)
    · split at got
      · obtain ⟨v, row, rfl⟩ := Option.map_eq_some_iff.mp got
        exact old _ v row
      · exact old id t got

theorem Frame.masks {s : KernelState} {u : KernelData} (frame : Frame s.external u)
    (old : MachineSignals.NoTaskBlocksSigkill s ∧ MachineSignals.ActiveSigkillQueuedDying s) :
    MachineSignals.NoTaskBlocksSigkill {s with external := u} ∧
    MachineSignals.ActiveSigkillQueuedDying {s with external := u} := by
  cases frame with
  | unchanged => exact old
  | @allocated _ id parent child _ newGroup _ found _ _ rows =>
    -- Settle PID 1's row first: the flag reset keeps masks, queues and exit work.
    let mid : KernelState := {s with external := s.external.modifyTask pid1 forkSettled}
    have settledAt : ∀ {q t}, mid.external.task? q = some t →
        ∃ v, s.external.task? q = some v ∧ (t = forkSettled v ∨ t = v) := by
      intro q t hit
      change (s.external.modifyTask pid1 forkSettled).task? q = some t at hit
      rw [Procs.task?_modifyTask] at hit
      split at hit
      · obtain ⟨v, row, rfl⟩ := Option.map_eq_some_iff.mp hit
        exact ⟨v, row, .inl rfl⟩
      · exact ⟨t, hit, .inr rfl⟩
    have settled : MachineSignals.NoTaskBlocksSigkill mid ∧ MachineSignals.ActiveSigkillQueuedDying mid := by
      refine ⟨?_, WeakSignalFrame.activeSigkillQueuedDying (s := s) (u := mid) ⟨?_, ?_, ?_, ?_⟩ old.2⟩
      · intro q t hit
        obtain ⟨v, row, rfl | rfl⟩ := settledAt hit
        · exact old.1 _ v row
        · exact old.1 _ _ row
      · intro q
        change ((s.external.modifyTask pid1 forkSettled).task? q).map Task.exitWork = _
        rw [Procs.task?_modifyTask]
        split
        · rw [Option.map_map]; rfl
        · rfl
      · exact fun q p hit => ⟨p, hit, rfl, rfl⟩
      · intro q t hit i mem _
        obtain ⟨_, row, rfl | rfl⟩ := settledAt hit <;> exact ⟨_, row, mem⟩
      · exact fun q p hit i mem _ => ⟨p, hit, mem⟩
    apply masks_fork_of_tables (s := mid) (u := {s with external := _}) id (forkSettled parent) settled
      ⟨pid1, by
        change (s.external.modifyTask pid1 forkSettled).task? pid1 = _
        rw [Procs.task?_modifyTask, if_pos rfl, found]; rfl⟩
    · intro t hit
      simp only [KernelData.task?, rows.tasks, Std.TreeMap.get?_eq_getElem?,
        Std.TreeMap.getElem?_insert, Std.ReflCmp.compare_self, ite_true, Option.some.injEq] at hit
      subst t
      exact ⟨rows.signals, rows.mask⟩
    · intro g hit
      simp only [KernelData.process?, rows.groups, Std.TreeMap.get?_eq_getElem?,
        Std.TreeMap.getElem?_insert, Std.ReflCmp.compare_self, ite_true, Option.some.injEq] at hit
      subst g
      exact rows.shared
    · exact fun _ diff => insert_other (k := s.external.modifyTask pid1 forkSettled)
        (by rw [rows.tasks]; rfl) diff
    · intro q diff
      simp only [KernelData.process?, rows.groups, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert]
      split
      · rename_i eq
        exact (diff (congrArg ProcessId.leaderTid (Std.LawfulEqOrd.eq_of_compare eq))).elim
      · rfl

/-- Driver release on a returning fork sees PID 1 still selected and the
original KVM tables. The syscall result therefore has the handler's kernel. -/
theorem result_raw {s : KernelState} {args answers cpu r} (mi : MachineInv s)
    (selected : s.external.current = some pid1)
    (dispatched : Syscalls.execute s.external 57 args answers cpu = .ok r) :
    Frame s.external r.kernel ∧ ∃ v last,
      Fork.execute.run {kernel := s.external, answers, cpu} = .ok (v, last) ∧
      r.kernel = last.kernel ∧ r.outcome = .returns v := by
  have which : catalog.lookup 57 = some (Handler.returning fun _ => Fork.execute) := rfl
  obtain ⟨v, last, _, _, ran, _, _, _⟩ := Files.dispatch_return which dispatched
  have frame := raw selected ran
  obtain ⟨current, _, files, kvm⟩ := frame.tables
  have clean := Contracts.Attempt.noKvm_of_tables mi.pid1.noKvm files kvm
  have present : last.kernel.currentTask?.isSome = true := by
    obtain ⟨parent, found, _⟩ := mi.pid1.pid1Process.task
    obtain ⟨t, hit, _⟩ := frame.pid1_to found
    simp [KernelData.currentTask?, current, selected, hit]
  obtain ⟨out, same⟩ := fork_dispatch_kernel ran clean.allKvmReferenced present dispatched
  exact ⟨same ▸ frame, v, last, ran, same, out⟩

theorem result {s : KernelState} {args answers cpu r} (mi : MachineInv s)
    (selected : s.external.current = some pid1)
    (dispatched : Syscalls.execute s.external 57 args answers cpu = .ok r) :
    Frame s.external r.kernel ∧ ∃ v, r.outcome = .returns v := by
  obtain ⟨frame, v, _, _, _, out⟩ := result_raw mi selected dispatched
  exact ⟨frame, v, out⟩

theorem pending {s : KernelState} {tid answers r} (mi : MachineInv s)
    (call : KernelData.PendingSyscall s.external tid) (number : Engine.syscallNumber call.entry.context = 57)
    (dispatched : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) :
    Frame s.external r.kernel ∧ ∃ v, r.outcome = .returns v := by
  have parent : tid = pid1 := by
    apply Classical.byContradiction
    intro child
    have listed := mi.childCalls.pending_number child call
    rw [number] at listed
    exact absurd listed (by decide)
  subst tid
  rw [number] at dispatched
  exact result mi call.selected dispatched

theorem completed {s u : KernelState} {tid answers r es} (mi : MachineInv s)
    (call : KernelData.PendingSyscall s.external tid) (number : Engine.syscallNumber call.entry.context = 57)
    (dispatched : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r)
    (done_ : Engine.completeSyscall P s tid r = .next u es) :
    Files.defaultActions u.external ∧ Seccomp u ∧ MachineSignals.NoTaskBlocksSigkill u ∧
      MachineSignals.ActiveSigkillQueuedDying u := by
  obtain ⟨frame, value, out⟩ := pending mi call number dispatched
  have ready := frame.ready (Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions)
  have kept := ScheduleRows.complete ready (by rw [out]; exact fun _ _ => nofun) done_
  have masks := frame.masks mi.masks
  exact ⟨kept.actions ready.actions, kept.filters (frame.filters mi.seccomp),
    kept.unblocked masks.1, kept.queues.queued_dying masks.2⟩

theorem observed {s u : KernelState} {answers c es} (mi : MachineInv s)
    (seen : (Edge.mk s (.reply answers) u es).call = some c) (number : c.nr = 57)
    (step : Engine.step P s (.reply answers) = .next u es) :
    Files.defaultActions u.external ∧ Seccomp u ∧ MachineSignals.NoTaskBlocksSigkill u ∧
      MachineSignals.ActiveSigkillQueuedDying u := by
  obtain ⟨call, _, nr, args, _⟩ := Contracts.Attempt.call_reply rfl seen
  obtain ⟨r, ran, done_⟩ := Files.reply_dispatch_of_allow (tid := c.tid)
    (fun ref _ => by simp [Engine.seccompVerdict, mi.seccomp c.tid ref.task (Option.get_mem ref.present)])
    step seen rfl
  simp only [nr, args, BitVec.ofNat_toNat] at ran
  exact completed mi call (BitVec.eq_of_toNat_eq (nr.symm.trans number)) ran done_

end ProvableZdr.Gate.Proof.ForkRows
