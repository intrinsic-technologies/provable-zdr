import ProvableZdr.Gate.Proof.Machine.KernelFrame.Exec
import ProvableZdr.Gate.Proof.Machine.ProcessExitGroup
import ProvableZdr.Gate.Proof.Machine.ProcessArch

namespace ProvableZdr.Gate.Proof.KernelFrame
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs

theorem EngineDescriptorFrame.refl (s : KernelState) (exec : Tid → Prop) :
    EngineDescriptorFrame s s.external exec :=
  fun _ t _ hit live image => .inl ⟨⟨t, hit, live, image⟩, fun _ _ _ h => h⟩

theorem completed_pending {s u : KernelState} {tid d answers r es}
    (mi : MachineInv s) (step : Engine.step P s d = .next u es)
    (call : KernelData.PendingSyscall s.external tid) (reply : d = .reply answers)
    (pending : s.external.pendingSyscall? tid = some call)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) :
    Engine.completeSyscall P s tid r = .next u es := by
  subst d
  obtain ⟨current, found, _⟩ := pendingSyscall_lookup call
  simpa only [Engine.step, current, Option.isNone_some, Bool.false_and, Bool.false_eq_true,
    ite_false, pending, Engine.replySyscall, Engine.seccompVerdict, mi.seccomp tid call.task found, ran] using step

private theorem only_child {k m : KernelData} {child tid id old task}
    (before : ProcessDomain k child) (after : ProcessDomain m child)
    (off : tid ≠ pid1) (row : k.task? tid = some old) (childId : id ≠ pid1)
    (now : m.task? id = some task) : id = tid := by
  have member {v : KernelData} {i t} (hit : v.task? i = some t) : i ∈ v.tasks :=
    Std.TreeMap.mem_iff_isSome_getElem?.mpr (Option.isSome_of_eq_some hit)
  exact Option.some.inj (((after.task id (member now)).resolve_left childId).trans
    ((before.task tid (member row)).resolve_left off).symm)

private theorem exits_no_live {s u : KernelState} {tid r es task}
    (done_ : Engine.completeSyscall P s tid r = .next u es) (out : r.outcome = .exits)
    (row : r.kernel.task? tid = some task) (live : ∀ w, task.phase ≠ .exiting w) : False := by
  have active : task.exitWork = none := by
    cases phase : task.phase <;> simp [Task.exitWork, phase] <;> exact (live _ phase).elim
  simp only [Engine.completeSyscall, Rseq.guardTransition, out, row, Option.any_some, active,
    Option.isNone_none, Bool.true_or, ite_true] at done_
  split at done_ <;> contradiction

private theorem nonparent {s : KernelState} {tid} (mi : MachineInv s)
    (call : KernelData.PendingSyscall s.external tid)
    (number : Engine.syscallNumber call.entry.context = 59 ∨ Engine.syscallNumber call.entry.context = 231) :
    tid ≠ pid1 := by
  rintro rfl
  obtain ⟨_, row, phase⟩ := pendingSyscall_lookup call
  obtain ⟨_, _, regs⟩ := mi.pid1Ctx.pending row phase
  have listed := regs.1.allowed
  rcases number with nr | nr <;> rw [nr] at listed <;> exact absurd listed (by decide)

theorem engine_descriptor_exec {s u : KernelState} {tid answers r es}
    (mi : MachineInv s) (call : KernelData.PendingSyscall s.external tid)
    (nr : Engine.syscallNumber call.entry.context = 59)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r)
    (done_ : Engine.completeSyscall P s tid r = .next u es) :
    EngineDescriptorFrame s r.kernel (fun id => id = tid ∧ Engine.syscallNumber call.entry.context = 59) := by
  obtain ⟨index, facts⟩ := mi.procs
  obtain ⟨result, descriptor⟩ := Procs.ExecCall.dispatch_descriptors mi facts call nr ran
  obtain ⟨_, row, _⟩ := pendingSyscall_lookup call
  have off := nonparent mi call (.inl nr)
  intro id task child now live _
  generalize outcome : r.outcome = out at result
  have domain : ProcessDomain r.kernel index := by
    cases result with
    | returns v h | executes _ _ h => exact h.facts.domain
    | exits h => exact h.domain
  obtain rfl := only_child facts.domain domain off row child now
  refine .inr ⟨⟨rfl, nr⟩, ?_⟩
  intro fd _ e source stays
  obtain ⟨old, table, file, was, tab, slot, opened⟩ := source
  cases Option.some.inj (row.symm.trans was)
  cases result with
  | exits _ => exact (exits_no_live done_ outcome now live).elim
  | returns v _ =>
    obtain ⟨taskId, tables, files⟩ := descriptor.refused v outcome
    rw [now, Option.map_some, Option.some.injEq] at taskId
    exact ⟨task, table, file, now, by simpa only [taskId, KernelData.fileTable?, tables] using tab,
      slot, files ▸ opened⟩
  | executes ip sp _ =>
    obtain ⟨t, dest, hit, held, shape, resolved⟩ := descriptor.installed ip sp outcome table tab
    have keep : dest.descriptors.get? fd = some e := by
      rw [shape]
      simpa only [FileTable.closeOnExec, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_filter',
        show table.descriptors[fd]? = some e from slot, Option.filter_some, stays] using
        (show (some e : Option DescriptorEntry).filter (fun x => !x.closeOnExec) = some e from by simp [stays])
    obtain ⟨f', present⟩ := Option.isSome_iff_exists.mp (resolved fd e keep (Option.isSome_of_eq_some opened))
    exact ⟨t, dest, f', hit, held, keep, present⟩

theorem engine_descriptor_exitGroup {s u : KernelState} {tid answers r es}
    (mi : MachineInv s) (call : KernelData.PendingSyscall s.external tid)
    (nr : Engine.syscallNumber call.entry.context = 231)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r)
    (done_ : Engine.completeSyscall P s tid r = .next u es) (exec : Tid → Prop) :
    EngineDescriptorFrame s r.kernel exec := by
  obtain ⟨_, facts⟩ := mi.procs
  obtain ⟨out, result⟩ := Procs.ExitGroupCall.dispatchResult mi facts call nr ran
  intro id task child now live _
  obtain rfl := only_child facts.domain result.domain (nonparent mi call (.inr nr))
    (pendingSyscall_lookup call).2.1 child now
  exact (exits_no_live done_ out now live).elim

theorem engine_descriptor_arch {s : KernelState} {tid answers r} (mi : MachineInv s)
    (call : KernelData.PendingSyscall s.external tid) (nr : Engine.syscallNumber call.entry.context = 158)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) (exec : Tid → Prop) :
    EngineDescriptorFrame s r.kernel exec := by
  obtain ⟨_, rfl | rfl⟩ := Procs.arch_result mi call nr ran
  · exact .refl _ _
  · obtain ⟨_, old, ph⟩ := pendingSyscall_lookup call
    let changed := {call.task with phase := Task.Phase.syscall (VM.withFS call.entry (Engine.syscallArguments call.entry.context).arg2)}
    change EngineDescriptorFrame s (s.external.setTask tid changed) exec
    intro id t off hit live image
    have rows := task?_setTask s.external tid id changed
    rw [rows] at hit
    obtain ⟨b, was, alive, space, table⟩ : ∃ b, s.external.task? id = some b ∧
        (∀ w, b.phase ≠ .exiting w) ∧ t.space = b.space ∧ t.fileTable = b.fileTable := by
      split at hit
      · subst id; cases hit
        exact ⟨call.task, old, fun w => by rw [ph]; nofun, rfl, rfl⟩
      · exact ⟨t, hit, live, rfl, rfl⟩
    have found : (s.external.setTask tid changed).task? id = some t := rows.trans hit
    have before := childExecutable_of_task (s := s) (u := {s with external := s.external.setTask tid changed})
      (fun _ => rfl) found was space
    refine .inl ⟨⟨b, was, alive, before.symm.trans image⟩, ?_⟩
    intro fd _ e source
    obtain ⟨v, prior, slot⟩ := resolved_iff.mp source
    cases Option.some.inj (was.symm.trans prior)
    exact resolved_iff.mpr ⟨t, found, table ▸ slot⟩

end ProvableZdr.Gate.Proof.KernelFrame
