import ProvableZdr.Gate.Proof.Machine.KernelFrame.ReplyHandlers
import ProvableZdr.Gate.Proof.Sub.KfChild.Cr2Rows

/-! # Saved fault records through `execve`

The fault-record counterpart of `Execs.execute_files_filters` and
`KernelFrame.childExecveFilesFilters`: every task the gate child's `execve` leaves keeps or copies
a saved fault record of the kernel before it (`HandlerTasks`, `Departs.taskRows`, and the
`fresh.signalFault = cur.signalFault` conjunct of `Installed`). -/

namespace ProvableZdr.Gate.Proof.Sub.KfChild
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls Execs Walk

theorem rows_clear {k u : KernelData} (rows : HandlerTasks k u) (old : Clear k) : Clear u := by
  intro tid t found
  obtain ⟨prior, was, _, _, fault⟩ := rows tid t found
  rw [fault]
  exact old tid prior was

theorem installed_clear {k u : KernelData} {tid : Tid} {task : Task}
    (installed : Installed k u tid task) (old : Clear k) : Clear u := by
  obtain ⟨mid, built, cur, fresh, _, _, _, departs, found, _, _, released, tasks, _, _, _, _,
    _, _, _, _, _, _, _, _, _, fault⟩ := installed.shape
  have before := rows_clear departs.taskRows old
  intro q t hit
  simp only [KernelData.task?, released.tasks, tasks, Std.TreeMap.get?_eq_getElem?,
    Std.TreeMap.getElem?_insert, tid_compare_eq] at hit
  split at hit
  · cases hit
    rw [fault]
    exact before _ _ found
  · exact before q t hit

set_option maxHeartbeats 3200000 in
/-- `execve` by the lone gate child keeps or copies every saved fault record. -/
theorem execute_clear {k0 : KernelData} {tid : Tid} {task init : Task}
    {raw : RawArguments} (sockets : OnlyVsockSockets k0) (current : k0.current = some tid)
    (found : k0.task? tid = some task) (child : tid ≠ pid1)
    (leader : task.process.leaderTid = tid)
    (only : ∀ other t, k0.task? other = some t → other = tid ∨ other = pid1)
    (alone : ∀ other t, k0.task? other = some t → t.process = task.process → other = tid)
    (initFound : k0.task? pid1 = some init) (apart : init.process ≠ task.process)
    (holds : init.holdsResources = true) (differs : init.fileTable ≠ task.fileTable) :
    Outcomes (fun g => g = k0) (fun _ g => Clear k0 → Clear g) (Execve.execute raw) := by
  have handled : Handled k0 (k0.setTask tid (Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared task))) :=
    Handled.setCurrent current found rfl rfl rfl (fun _ pending => pending)
      (fun _ waits => .inl waits) (saved := fun _ _ => Coverage.PhaseKept.refl _)
  have handledL : Handled k0 (k0.setTask tid (LinuxLemmas.Execve.limitCleared task)) :=
    Handled.setCurrent current found rfl rfl rfl (fun _ pending => pending)
      (fun _ waits => .inl waits) (saved := fun _ _ => Coverage.PhaseKept.refl _)
  have clear1 := rows_clear handled.tasks
  have ret0 : ∀ (_ : BitVec 64) g, g = k0 → Clear k0 → Clear g := by
    rintro _ g rfl
    exact id
  have ret1 : ∀ (_ : BitVec 64) g, g = k0.setTask tid (Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared task)) →
      Clear k0 → Clear g := by
    rintro _ g rfl
    exact clear1
  have retL (_ : task.credentials.processLimitFlag = .possible) : ∀ (_ : BitVec 64) g,
      g = k0.setTask tid (LinuxLemmas.Execve.limitCleared task) → Clear k0 → Clear g := by
    rintro _ g rfl
    exact rows_clear handledL.tasks
  have currentTask0 : ∀ g, g = k0 → g.currentTask? = some task := by
    rintro g rfl
    simp [KernelData.currentTask?, current, found]
  have current1 : ∀ g, g = k0.setTask tid (Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared task)) → g.current = some tid := by
    rintro g rfl
    exact current
  have leaf : ∀ work, Outcomes (fun g => g = k0.setTask tid (Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared task)))
      (fun _ g => Clear k0 → Clear g) (Execve.complete work) := by
    intro work ctx last out at1 ran
    have eq1 : ctx.kernel = k0.setTask tid (Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared task)) := at1
    have found1 : (k0.setTask tid (Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared task))).task? tid =
        some (Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared task)) := by rw [task?_setTask, ite_eq_left rfl]
    have elsewhere (other : Tid) (ne : other ≠ tid) :
        (k0.setTask tid (Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared task))).task? other = k0.task? other := by
      rw [task?_setTask, ite_eq_right (fun eq => ne eq.symm)]
    have only1 : ∀ other t, (k0.setTask tid (Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared task))).task? other = some t →
        other = tid ∨ other = pid1 := by
      intro other t got
      by_cases same : other = tid
      · exact .inl same
      · exact only other t (elsewhere other same ▸ got)
    have initFound1 : (k0.setTask tid (Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared task))).task? pid1 = some init := by
      rw [elsewhere pid1 (Ne.symm child)]
      exact initFound
    rcases complete_run (ctx := ctx) (task := Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared task)) (init := init)
        (by rw [eq1]; exact fun id sock got => sockets id sock got) (by rw [eq1]; exact current)
        (by rw [eq1]; exact found1) child leader (by rw [eq1]; exact only1)
        (by rw [eq1]; exact initFound1) apart holds differs ran with
      ⟨departs, _⟩ | ⟨installed, _⟩
    · rw [eq1] at departs
      exact fun old => rows_clear departs.taskRows (clear1 old)
    · rw [eq1] at installed
      exact fun old => installed_clear installed (clear1 old)
  have peersEmpty : ((k0.threadsInOrder task.process).filter (fun x => x.1 != tid)).isEmpty =
      true := by
    rw [List.isEmpty_iff, List.filter_eq_nil_iff]
    rintro ⟨a, b⟩ mem
    unfold KernelData.threadsInOrder at mem
    obtain ⟨listed, grouped⟩ := List.mem_filter.mp (List.mem_mergeSort.mp mem)
    have was : k0.task? a = some b := by
      simpa only [KernelData.task?, Std.TreeMap.get?_eq_getElem?] using
        Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp listed
    have same : b.process = task.process := by simpa using grouped
    simp [alone a b was same]
  intro ctx last out start ran
  exact Outcomes.execute (T := fun _ g => Clear k0 → Clear g) (raw := raw) current found peersEmpty ret0 retL ret1 leaf
    start ran

/-- `execve` (59) by the gate child keeps or copies every saved fault record. -/
theorem exec_clear {s answers t r}
    (mi : MachineInv s) (call : KernelData.PendingSyscall s.external t)
    (number : Engine.syscallNumber call.entry.context = 59)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) :
    Clear s.external → Clear r.kernel := by
  obtain ⟨current, found, phase⟩ := pendingSyscall_lookup call
  have child : t ≠ Spec.Gate.pid1 := by
    rintro rfl
    obtain ⟨pc, _, registers⟩ := mi.pid1Ctx.pending found phase
    have listed := registers.1.allowed
    rw [number] at listed
    exact absurd listed (by decide)
  obtain ⟨_, alone, init, initFound, holds, differs, apart⟩ := KernelFrame.childApart mi found child
  obtain ⟨index, facts⟩ := mi.procs
  have leader : call.task.process.leaderTid = t := by
    rw [facts.leaders t call.task found]
    rfl
  rw [number] at ran
  exact Walk.dispatch_rel (R := fun g => Clear s.external → Clear g)
    (post := fun _ => True)
    (handler := fun raw => LinuxUser.Syscalls.growingStacks
      (LinuxUser.Syscalls.Execve.execute raw)) rfl
    (fun body => Walk.retry_exit (P := fun g => Quiet s.external g ∧ OnlyVsockSockets g)
      (Q := fun _ g => (Clear s.external → Clear g) ∧ True)
      (fun g id start count permissions kind held =>
        ⟨held.1.trans (Quiet.grow g id start count permissions kind), fun sid sock got =>
          held.2 sid sock (KernelFrame.grow_socket g id start count permissions kind sid ▸ got)⟩)
      (fun {ctx l v} held stage => by
        obtain ⟨quiet, sockets⟩ := held
        have lookup : ∀ x, ctx.kernel.task? x = s.external.task? x := fun x => by
          simp only [KernelData.task?, quiet.tasks]
        have grouped : ∀ other t', ctx.kernel.task? other = some t' → t'.process = call.task.process →
            other = t := by
          intro other t' got same
          rcases alone other t' ((lookup other).symm.trans got) with mine | isInit
          · exact mine
          · subst isInit
            obtain rfl : init = t' :=
              Option.some.inj (initFound.symm.trans ((lookup _).symm.trans got))
            exact (apart same).elim
        have exec := execute_clear (init := init) sockets (quiet.current.trans current)
          ((lookup t).trans found) child leader
          (fun other t' got => alone other t' ((lookup other).symm.trans got))
          grouped ((lookup _).trans initFound) apart holds differs rfl stage
        exact ⟨fun old => exec (FaultRows.Same.clear (FaultRows.Same.of_tasks quiet.tasks) old),
          trivial⟩)
      ⟨.refl _, mi.sockets⟩ body)
    (fun held quiet => fun old => FaultRows.Same.clear (FaultRows.Same.of_tasks quiet.tasks) (held old))
    ran |>.1

end ProvableZdr.Gate.Proof.Sub.KfChild
