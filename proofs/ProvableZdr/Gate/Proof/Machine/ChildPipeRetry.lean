import ProvableZdr.Gate.Proof.Machine.ChildPipeRead
import ProvableZdr.Gate.Proof.Machine.ResumeTrace
import ProvableZdr.Gate.LinuxLemmas.Close
import ProvableZdr.Gate.LinuxLemmas.ResumeCurrent

namespace ProvableZdr.Gate.Proof.ChildFds
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls

/-- A pipe-read interrupt returns a restart code. Only the retry body can park again. -/
private theorem pipe_step_reparked {tid t entry w file body} {c mid : Context}
    (source : PipeReadOf w file) (chosen : Resume.ChosenBody tid t entry w body)
    (ran : body.run c = .ok (.blocked, mid)) : PipeReadParked c.kernel mid.kernel file := by
  have interrupt : BlockEntry.NeverBlocks (Pipe.interruptRead file) := by
    unfold Pipe.interruptRead
    repeat' nonblocking_step
  rcases source with ⟨addr, n, rfl⟩ | ⟨bs, n, rfl⟩ <;> cases chosen with
  | interrupt eq => cases eq; exact (interrupt ran).elim
  | retry eq => cases eq; exact pipe_read_reparked _ _ _ ran
  | signal eq => cases eq

private theorem held_pipe_read {k : KernelData} {tid t e w file}
    (row : k.task? tid = some t) (phase : t.phase = .blocked e w) (pipe : PipeReadOf w file) :
    k.openFileHeld file = true := by
  apply Bool.or_eq_true_iff.mpr; left
  apply Bool.or_eq_true_iff.mpr; right
  refine List.any_eq_true.mpr ⟨(tid, t), Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr row, ?_⟩
  rcases pipe with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> simp [Task.heldWait, phase, Wait.references]

/-- When a pipe retry records another block, the new wait pins the original OFD during
release. The borrower gives back the CPU with the same file table and descriptor entries. -/
theorem reblocked_pipe_read {k u : KernelData} {tid t entry w file body committed es} {c mid : Context}
    (source : PipeReadOf w file) (chosen : Resume.ChosenBody tid t entry w body)
    (start : c.kernel = Resume.started k tid t entry) (ran : body.run c = .ok (.blocked, mid))
    (recorded : Resume.Recorded w entry mid.kernel .blocked committed)
    (released : (let final := {committed with current := Resume.restoredSelection k committed .blocked}
      final.releaseOpenFilesChecked (w.releaseOrder final.openFileHeld)) = .ok (u, es)) :
    ∃ new reason, u.task? tid = some new ∧ new.phase = .blocked entry reason ∧
      PipeReadOf reason file ∧ new.fileTable = t.fileTable ∧ u.fileTables = k.fileTables := by
  obtain ⟨caller, b, en, reason, selected, found, pending, pipe, update⟩ := pipe_step_reparked source chosen ran
  rw [start] at selected found update
  cases Option.some.inj (show some tid = some caller from selected)
  have row : (Resume.started k tid t entry).task? tid = some {t with phase := .syscall entry} := by
    unfold Resume.started
    simp [task?_setTask]
  cases Option.some.inj (row.symm.trans found)
  cases pending
  cases recorded
  let final := {mid.kernel with current := k.current}
  change final.releaseOpenFilesChecked (w.releaseOrder final.openFileHeld) = .ok (u, es) at released
  have parked : final.task? tid = some {{t with phase := .syscall entry} with phase := .blocked entry reason} := by
    change mid.kernel.task? tid = _
    rw [update]
    simp [task?_setTask]
  have held := held_pipe_read parked rfl pipe
  have noRelease : w.releaseOrder final.openFileHeld = [] := by
    rcases source with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> simp [Wait.releaseOrder, Wait.references, held]
  rw [noRelease] at released
  have empty : final.releaseOpenFilesChecked [] = .ok (final, []) := by
    simp [KernelData.releaseOpenFilesChecked, pure, Except.pure, KernelData.releaseOutputs_self]
  rw [empty] at released
  have lastEq : final = u := congrArg Prod.fst (Except.ok.inj released)
  rw [← lastEq]
  exact ⟨_, reason, parked, rfl, pipe, rfl, by change mid.kernel.fileTables = _; rw [update]; rfl⟩


private def NoExit (op : SysM Outcome) : Prop :=
  ∀ {c l : Context}, op.run c = .ok (.exits, l) → False

private theorem then_noExit {α} {a : SysM α} {f : α → SysM Outcome}
    (next : ∀ x, NoExit (f x)) : NoExit (a >>= f) := by
  intro c l ran
  obtain ⟨x, mid, _, tail⟩ := Contracts.Attempt.run_bind_ok ran
  exact next x tail

private theorem neverExit_block (w : Wait) : NoExit (Syscalls.block w) := by
  intro c l ran
  cases (Contracts.Attempt.block_run_frame ran).1

local macro "pipe_outcome" : tactic => `(tactic| first
  | exact neverExit_block _
  | (show NoExit (pure (.returns _)); intro _ _ ran; cases ran)
  | (show NoExit (throw _); intro _ _ ran; cases ran)
  | (show NoExit (throw _ >>= _); intro _ _ ran; cases ran)
  | (apply then_noExit; intro x; try dsimp +zetaHave only)
  | split)

private theorem pipe_body_noExit {tid t entry w file body}
    (source : PipeReadOf w file) (chosen : Resume.ChosenBody tid t entry w body) : NoExit body := by
  have retry (bs n) : NoExit (Pipe.resumeRead file bs n) := by
    unfold Pipe.resumeRead
    apply then_noExit
    rintro ⟨o, p⟩
    dsimp only
    rw [read_pass_def]
    repeat' pipe_outcome
  have interrupt : NoExit (Pipe.interruptRead file) := by
    unfold Pipe.interruptRead
    apply then_noExit
    rintro ⟨o, p⟩
    repeat' pipe_outcome
  rcases source with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> cases chosen with
  | signal eq => cases eq
  | interrupt eq => cases eq; exact @interrupt
  | retry eq => cases eq; apply retry

private theorem pipe_body_rows {tid t entry w file body} {c mid : Context} {out}
    (source : PipeReadOf w file) (chosen : Resume.ChosenBody tid t entry w body)
    (ran : body.run c = .ok (out, mid)) :
    Handled c.kernel mid.kernel ∧ Resume.ReleaseOk w.references mid.kernel := by
  rcases source with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> cases chosen with
  | signal eq => cases eq
  | interrupt eq =>
    cases eq
    have rows := (Resume.pipeInterruptRead _ (.refl _) ran).1
    exact ⟨rows, (privconst% ProvableZdr.Gate.Proof.Machine.ChildResume
      ProvableZdr.Gate.Proof.Resume.pipeLicense) (source := fun _ => True) rfl rfl trivial rows ran⟩
  | retry eq =>
    cases eq
    have rows := (Resume.pipeResumeRead _ _ _ (.refl _) ran).1
    exact ⟨rows, (privconst% ProvableZdr.Gate.Proof.Machine.ChildResume
      ProvableZdr.Gate.Proof.Resume.pipeLicense) (source := fun _ => True) rfl rfl trivial rows ran⟩

/-- A blocked task after its pipe read retry is holding the same pipe description.
Recording a scalar return parks or interrupts the caller, so only another block can reach here. -/
theorem retryTrace_pipe_read {k u : KernelData} {tid t entry w file new e reason}
    (source : PipeReadOf w file) (trace : Resume.RetryTrace k u tid t entry w)
    (found : u.task? tid = some new) (blocked : new.phase = .blocked e reason) :
    e = entry ∧ PipeReadOf reason file ∧ new.fileTable = t.fileTable ∧ u.fileTables = k.fileTables := by
  obtain ⟨chosen, start, ran, recorded, released⟩ := trace
  cases recorded with
  | exits => exact (pipe_body_noExit source chosen ran).elim
  | blocked task saved why current pending =>
    obtain ⟨after, reason', got, phase, pipe, table, tables⟩ :=
      reblocked_pipe_read source chosen start ran (.blocked task saved why current pending) released
    cases Option.some.inj (found.symm.trans got)
    cases phase.symm.trans blocked
    exact ⟨rfl, pipe, table, tables⟩
  | returns caller cur val current row =>
    obtain ⟨_, releaseOk⟩ := pipe_body_rows source chosen ran
    -- A returning gate-wait body keeps the selection it started with (the resumed task).
    have gate : GateWait w := by rcases source with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> trivial
    have sel := LinuxLemmas.ResumeCurrent.returns_current gate chosen.chosen ran
    rw [current, start] at sel
    cases Option.some.inj (show some tid = some caller from sel.symm)
    have quiet := Resume.releaseMany (run := released) (by
      rcases releaseOk with sockets | plain
      · exact .inl sockets
      · refine .inr (fun id member => plain id ?_)
        rcases source with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> exact (List.mem_filter.mp member).1)
    rw [KernelData.task?, quiet.tasks] at found
    change ((_: KernelData).setTask tid (Resume.returnedTask cur entry w val)).task? tid = some new at found
    rw [task?_setTask, ite_eq_left rfl] at found
    cases found
    dsimp only [Resume.returnedTask] at blocked
    split at blocked <;> cases blocked


open Resume Walk Transfers

/-- A child retry that leaves an engine read blocked retains the description named
by its saved argument. The process domain allows only one non-init task. -/
theorem readWaits_child_resume {s u : KernelState} {tid answers es}
    (mi : MachineInv s) (child : tid ≠ pid1)
    (step : Engine.step P s (.resume tid answers) = .next u es) : BlockedReadPipe u := by
  obtain ⟨result, ran, rfl⟩ := Resume.resume_cases step
  obtain ⟨index, facts⟩ := mi.procs
  obtain ⟨g, m, task, entry, wait, pre, post, found, phase, rows, trace⟩ :=
    resume_trace (Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions)
      mi.sockets (fun t e w => facts.waits tid t e w) ran
  intro id new e reason other engine row blocked number
  change result.kernel.task? id = some new at row
  have member {q t} (got : s.external.task? q = some t) : q ∈ s.external.tasks :=
    Std.TreeMap.mem_iff_isSome_getElem?.mpr (Option.isSome_of_eq_some got)
  have same : id = tid := by
    by_cases different : id = tid
    · exact different
    obtain ⟨old, was, _⟩ := rows.others id new different row
    exact Option.some.inj
      (((facts.domain.task id (member was)).resolve_left other).trans
        ((facts.domain.task tid (member found)).resolve_left child).symm)
  subst id
  obtain ⟨space, _, saved, _⟩ := rows.self new row
  have eq := saved e (.inl ⟨reason, blocked⟩)
  subst e
  have exe := childExecutable_of_task (s := s) (u := {s with external := result.kernel})
    rows.exe row found space
  obtain ⟨file, source, slot⟩ := mi.childFds.readWaits child (exe.symm.trans engine) found phase number
  have mid : m.task? tid = some new := by simpa only [KernelData.task?, post.tasks] using row
  obtain ⟨_, pipe, table, tables⟩ := retryTrace_pipe_read source trace mid blocked
  exact ⟨file, pipe, by
    simpa only [descriptorId, row, found, Option.bind_eq_bind, Option.bind_some, table,
      KernelData.fileTable?, post.tables, tables, pre.tables] using slot⟩

end ProvableZdr.Gate.Proof.ChildFds
