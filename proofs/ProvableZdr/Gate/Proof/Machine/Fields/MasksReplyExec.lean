import ProvableZdr.Gate.Proof.Machine.Fields.MasksExecComplete
import ProvableZdr.Gate.Proof.Machine.Fields.MasksReplySimple

namespace ProvableZdr.Gate.Proof.MaskSteps.Exec
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUser.Syscalls LinuxUserProofs Walk Execs

set_option maxHeartbeats 3200000 in
private theorem execute {k0 : KernelData} {tid : Tid} {task : Task} {raw : RawArguments} {entry}
    (m : ExitState k0) (ready : Files.DeliveryReady k0) (sockets : OnlyVsockSockets k0)
    (current : k0.current = some tid) (found : k0.task? tid = some task)
    (phase : task.phase = .syscall entry) (child : tid ≠ pid1) (leader : task.process.leaderTid = tid)
    (alone : ∀ other t, k0.task? other = some t → t.process = task.process → other = tid) :
    Outcomes (fun g => g = k0) (fun _ g => Rows g) (Execve.execute raw) := by
  let cleared := k0.setTask tid (LinuxLemmas.Execve.limitCleared task)
  have m1 : ExitState (k0.setTask tid (Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared task))) :=
    ⟨m.1.set found _ ⟨id,id,fun _ _ mem _ => mem⟩,
      m.2.setTask tid _ (fun e w ph => m.2 _ _ e w found ph)⟩
  have m1L : ExitState (cleared) :=
    ⟨m.1.set found _ ⟨id,id,fun _ _ mem _ => mem⟩,
      m.2.setTask tid _ (fun e w ph => m.2 _ _ e w found ph)⟩
  have ready1 : Files.DeliveryReady (k0.setTask tid (Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared task))) := by
    refine ⟨ready.root, ?_,ready.actions⟩
    rw [task?_setTask,ite_eq_right child]
    exact ready.init
  have ready1L : Files.DeliveryReady (cleared) := by
    refine ⟨ready.root, ?_,ready.actions⟩
    rw [task?_setTask,ite_eq_right child]
    exact ready.init
  have ret0 : ∀ g, g = k0 → Rows g := fun _ eq => eq ▸ m.1
  have ret1 : ∀ g, g = k0.setTask tid (Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared task)) → Rows g :=
    fun _ eq => eq ▸ m1.1
  have retL (_ : task.credentials.processLimitFlag = .possible) : ∀ g, g = cleared → Rows g :=
    fun _ eq => eq ▸ m1L.1
  have currentTask0 : ∀ g, g = k0 → g.currentTask? = some task := by
    rintro g rfl
    simp [KernelData.currentTask?, current, found]
  have current1 : ∀ g, g = k0.setTask tid (Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared task)) → g.current = some tid := by
    rintro g rfl
    exact current
  have leaf (work : PendingExec) : Outcomes (fun g => g = k0.setTask tid (Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared task)))
      (fun _ g => Rows g) (Execve.complete work) := by
    intro ctx last out eq1 ran
    have found1 : (k0.setTask tid (Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared task))).task? tid = some (Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared task)) := by
      rw [task?_setTask,ite_eq_left rfl]
    exact complete (task := Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared task)) (eq1 ▸ m1) (eq1 ▸ ready1) (by rw [eq1]; exact fun id sock hit => sockets id sock hit)
      (by rw [eq1]; exact current) (eq1 ▸ found1) phase child leader ran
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
  exact Outcomes.execute (T := fun _ g => Rows g) (raw := raw) current found peersEmpty (fun _ => ret0)
    (fun p _ => retL p) (fun _ => ret1) leaf start ran

theorem execve_rows {h s w answers t r} (inv : Invariant installed h s w) (mi : MachineInv s)
    (call : KernelData.PendingSyscall s.external t) (number : Engine.syscallNumber call.entry.context = 59)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) : Rows r.kernel := by
  obtain ⟨current, found, phase⟩ := pendingSyscall_lookup call
  have child : t ≠ Spec.Gate.pid1 := by
    rintro rfl
    obtain ⟨pc, _, registers⟩ := mi.pid1Ctx.pending found phase
    have listed := registers.1.allowed
    rw [number] at listed
    exact absurd listed (by decide)
  obtain ⟨_, alone, init, initFound, holds, differs, apart⟩ := ChildCases.childApart mi found child
  obtain ⟨index, facts⟩ := mi.procs
  have leader : call.task.process.leaderTid = t := by rw [facts.leaders t call.task found]; rfl
  have ready := Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions
  rw [number] at ran
  apply Masked.dispatch (Rows.of_fields mi.masks) (handler := fun raw => growingStacks (Execve.execute raw)) rfl _ ran
  intro last out body
  refine retry_exit (P := fun g => Quiet s.external g ∧ OnlyVsockSockets g) (Q := fun _ g => Rows g) ?_ ?_ ⟨.refl _,mi.sockets⟩ body
  · intro g id start count perm kind held
    refine ⟨held.1.trans (Quiet.grow g id start count perm kind), ?_⟩
    unfold StackGrowth.grow
    split <;> exact held.2
  · intro ctx last v held run
    obtain ⟨quiet,sockets⟩ := held
    have lookup (x : Tid) : ctx.kernel.task? x = s.external.task? x := by simp only [KernelData.task?,quiet.tasks]
    apply execute ⟨(Rows.of_fields mi.masks).tables quiet.tasks quiet.processes, facts.waits.of_tasks quiet.tasks⟩
      ((Handled.of_quiet quiet).ready ready) sockets (quiet.current.trans current) ((lookup t).trans found) phase child leader
      _ rfl run
    intro other t' got same
    rcases alone other t' ((lookup other).symm.trans got) with mine | isInit
    · exact mine
    · subst isInit
      obtain rfl := Option.some.inj (initFound.symm.trans ((lookup _).symm.trans got))
      exact (apart same).elim

end ProvableZdr.Gate.Proof.MaskSteps.Exec
