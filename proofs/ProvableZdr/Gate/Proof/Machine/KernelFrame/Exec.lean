import ProvableZdr.Gate.Proof.Machine.KernelFrame.Reply
import ProvableZdr.Gate.Proof.Machine.ProcessExec

namespace ProvableZdr.Gate.Proof.KernelFrame
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs

/-- An observed exec at a gate source comes from syscall 59 completing its native handler. -/
theorem executed_handler {s u : KernelState} {answers es tid task} (mi : MachineInv s)
    (step : Engine.step P s (.reply answers) = .next u es)
    (seen : executed ⟨s,.reply answers,u,es⟩ tid = true) (found : s.external.task? tid = some task) :
    ∃ (call : KernelData.PendingSyscall s.external tid) (r : Syscalls.Result) (ip sp : Nat),
      s.external.pendingSyscall? tid = some call ∧ Engine.syscallNumber call.entry.context = 59 ∧
      Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
        (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r ∧
      r.outcome = .executes ip sp ∧ Engine.completeSyscall P s tid r = .next u es := by
  have selected : s.external.current = some tid := by
    by_cases other : s.external.current = some tid
    · exact other
    · simp [executed, other] at seen
  have ne := noExecPhase mi found
  cases p : s.external.pendingSyscall? tid with
  | none => simp [executed, selected, found, ne, p] at seen
  | some call =>
    by_cases nr : Engine.syscallNumber call.entry.context = 59
    · have row := (pendingSyscall_lookup call).2.1
      simp only [Engine.step, selected, Option.isNone_some, Bool.false_and, Bool.false_eq_true,
        ite_false, p, Engine.replySyscall, Engine.seccompVerdict, mi.seccomp tid call.task row, nr] at step
      cases ran : Syscalls.execute s.external 59 (Engine.syscallArguments call.entry.context)
          answers (Engine.cpuInfo P) with
      | error why => rw [ran] at step; cases why <;> contradiction
      | ok r =>
        rw [ran] at step
        simp [executed, selected, found, ne, p, nr] at seen
        have ran' : Syscalls.execute s.external (59#64) (Engine.syscallArguments call.entry.context)
            answers (Engine.cpuInfo P) = .ok r := ran
        rw [ran'] at seen
        cases out : r.outcome <;> simp [out] at seen
        exact ⟨call, r, _, _, rfl, nr, nr ▸ ran, out, step⟩
    · simp [executed, selected, found, ne, p] at seen
      have other : Engine.syscallNumber call.entry.context ≠ 59#64 := nr
      rw [ite_eq_right other] at seen
      contradiction

theorem ExecTable.completed {s u : KernelState} {k id tid} (source : ExecTable s.external k tid id)
    (after : Completion k u.external) : ExecTable s.external u.external tid id := by
  intro old before
  obtain ⟨fresh, table, got, held, shape, resolves⟩ := source old before
  have row := after.rows.tasks tid
  rw [got, Option.map_some] at row
  obtain ⟨task, hit, _⟩ := Option.map_eq_some_iff.mp row
  obtain ⟨prior, was, keeps⟩ := after.child.tasks tid task hit
  cases Option.some.inj (got.symm.trans was)
  refine ⟨task, table, hit, ?_, shape, ?_⟩
  · simpa only [KernelData.fileTable?, after.rows.tables, keeps.2.1] using held
  · intro fd e slot file
    rw [after.rows.opened]
    exact resolves fd e slot file

/-- An executing reply at a machine-invariant source preserves exactly the non-CLOEXEC slots
of the old table, with their original pipe targets, through release and signal delivery. -/
theorem exec_keeps {s : KernelState} (mi : MachineInv s) (answers u es tid task table init)
    (step : Engine.step P s (.reply answers) = .next u es)
    (seen : executed ⟨s,.reply answers,u,es⟩ tid = true)
    (found : s.external.task? tid = some task) (before : s.external.fileTable? task.fileTable = some table)
    (alive : s.external.task? pid1 = some init) (apart : init.process ≠ task.process) :
    ∃ task' table', u.external.task? tid = some task' ∧
      u.external.fileTable? task'.fileTable = some table' ∧
      table'.descriptors.toList = table.closeOnExec.descriptors.toList ∧
      ∀ fd entry, table'.descriptors.get? fd = some entry → ∀ f,
        s.external.openFiles.openFiles.get? entry.openFileId = some f →
        ∃ f', u.external.openFiles.openFiles.get? entry.openFileId = some f' ∧ f'.target = f.target := by
  obtain ⟨call, r, ip, sp, pending, nr, run, out, done_⟩ := executed_handler mi step seen found
  have child : tid ≠ pid1 := by
    rintro rfl
    cases Option.some.inj (alive.symm.trans found)
    exact apart rfl
  have gate : childExecutable s tid ≠ some 4 := by
    intro engine
    have allowed := (mi.childCalls.engine.pending tid child call engine).1.allowed
    rw [nr] at allowed
    exact absurd allowed (by decide)
  obtain ⟨_, facts⟩ := mi.procs
  have installed := (Procs.ExecCall.dispatch_tables mi facts call nr run).2 ip sp out
  have after := childExecveFilesFilters mi call nr run
  have completed := completion after.1.1.ready after.2 done_
  have files := after.1.2.2.1.trans completed.child.files
  obtain rfl := Option.some.inj ((pendingSyscall_lookup call).2.1.symm.trans found)
  obtain ⟨t, dest, ht, hd, shape, resolves⟩ := installed.completed completed table before
  refine ⟨t, dest, ht, hd, congrArg _ shape, ?_⟩
  intro fd e slot f openFile
  obtain ⟨f', present⟩ := Option.isSome_iff_exists.mp (resolves fd e slot (Option.isSome_of_eq_some openFile))
  obtain ⟨f0, src, _, target⟩ := files.opened _ _ present
  cases Option.some.inj (openFile.symm.trans src)
  rw [shape] at slot
  change (table.descriptors.filter _).get? fd = some e at slot
  simp only [Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_filter'] at slot
  obtain ⟨was, stays⟩ := Option.filter_eq_some_iff.mp slot
  have stdio := (mi.childFds.gate tid _ table fd e f child found gate before was openFile).1 (by simpa using stays)
  obtain ⟨pipe, p⟩ := stdio.pipe
  exact ⟨f', present, target.eq (by rw [p]; exact ⟨nofun, nofun, nofun⟩)⟩

end ProvableZdr.Gate.Proof.KernelFrame
