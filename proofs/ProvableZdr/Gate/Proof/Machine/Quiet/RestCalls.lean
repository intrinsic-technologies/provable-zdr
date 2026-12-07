import ProvableZdr.Gate.Proof.Machine.Pid1Install
import ProvableZdr.Gate.Proof.Machine.ChildOpen
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Dispatch
import ProvableZdr.Gate.Contracts.Launch.ReturnPhase
import ProvableZdr.Gate.Contracts.Attempt.Wait
import ProvableZdr.Gate.Proof.Machine.Defs

/-! # PID 1's `open` and `pipe2` handlers, for the quiet supplier

Two handler facts that `QuietRest` (`RestOverflow.lean`) needs about a reply to one of PID 1's
descriptor calls, beside the table effects of `ForkHistoryFdsPid1.lean`:

* `open` (2) installs a file or a driver object, never a pipe end (`open_handler`), so it keeps
  PID 1 free of pipes;
* `open` and `pipe2` (293) keep the task table (`open_handler`, `pipe2_tasks`), so PID 1 has no
  signal pending after the handler and the reply returns to user mode (`reply_returned`): the call
  the edge reports has a result. -/

namespace ProvableZdr.Gate.Proof.QuietRest
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open LinuxUser.Syscalls.Files
open ProvableZdr.Gate.Contracts.Attempt

/-- A quiet step keeps PID 1 free of pipes: it keeps the task and descriptor tables, and every
open description it leaves was there with the same kind of target. -/
theorem pipeFree_quiet {s : KernelState} {k u : KernelData} (quiet : Quiet k u)
    (empty : NoGatePipes {s with external := k}) : NoGatePipes {s with external := u} := by
  intro fd f' held pipe target
  simp only [descriptorFile?, Option.bind_eq_bind, Option.bind_eq_some_iff] at held
  obtain ⟨t, ht, ft, hft, entry, hslot, hfile⟩ := held
  obtain ⟨f, was, _, kept⟩ := quiet.files.1 entry.openFileId f' hfile
  have old : descriptorFile? {s with external := k} pid1 fd = some f := by
    simp only [descriptorFile?, Option.bind_eq_bind, Option.bind_eq_some_iff]
    exact ⟨t, by simpa only [KernelData.task?, quiet.tasks] using ht, ft,
      by simpa only [KernelData.fileTable?, quiet.tables] using hft, entry, hslot, was⟩
  rcases kept with same | ⟨a, b, late, _⟩ | ⟨a, b, late, _⟩ | ⟨a, b, late, _⟩
  · exact empty fd f old pipe (same.symm.trans target)
  all_goals
    rw [target] at late
    cases late

/-- Copy of `Opens.effect_shape` (`Machine/ChildOpen.lean`) that keeps the kind of the installed
description: the file itself or a driver object, so not a pipe end. -/
theorem effect_target {k : KernelData} {rs : Open.Resources} {req : Open.Request}
    (choice : Open.Choice k rs req) :
    Quiet k (Open.effect k rs req choice).kernel ∨
      ∃ mid fd target, Quiet k mid ∧ (∀ pipe, target ≠ .pipe pipe) ∧
        (Open.effect k rs req choice).kernel = mid.installOpenFile rs.fileTableId fd
          { target := target, offset := 0, status := Open.openStatus req.flags }
          (req.flags &&& OpenFlags.O_CLOEXEC != 0) := by
  cases choice with
  | openedExisting reservation _ _ file md _ _ target next got =>
    obtain ⟨rfl, kind⟩ := Opens.opened_source got
    have plain : ∀ pipe, target ≠ .pipe pipe := by
      rcases kind with rfl | ⟨d, rfl⟩ <;> intro pipe eq <;> cases eq
    right
    simp only [Open.effect]
    run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
      `LinuxUser.Syscalls.Files.Open `LinuxUser.Syscalls.Files.Open.truncateOnOpen))))
    run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
      `LinuxUser.Syscalls.Files.Open `LinuxUser.Syscalls.Files.Open.installOpen))))
    split
    · exact ⟨_, _, _, Opens.Quiet.truncate next file 0 rs.credentials, plain, rfl⟩
    · exact ⟨_, _, _, .refl _, plain, rfl⟩
  | created reservation _ _ parent name parentMetadata _ inode _ =>
    right
    simp only [Open.effect]
    run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
      `LinuxUser.Syscalls.Files.Open `LinuxUser.Syscalls.Files.Open.create))))
    run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
      `LinuxUser.Syscalls.Files.Open `LinuxUser.Syscalls.Files.Open.installOpen))))
    refine ⟨_, _, _, (Quiet.same : Quiet k _), ?_, rfl⟩
    intro pipe eq
    cases eq
  | failed err why =>
    left
    simp only [Open.effect]
    cases why <;> first
      | exact Quiet.refl _
      | exact (Quiet.same : Quiet k _)
      | skip
    all_goals first
      | exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ => rfl, .of_eq rfl⟩
      | (rename_i state
         cases state <;> first
          | exact Quiet.refl _
          | exact Opens.Quiet.truncateContents k _ 0)

/-- `open` by PID 1 keeps the task table and installs no pipe end in PID 1's table. -/
theorem open_handler {s : KernelState} {raw answers cpu r}
    (cur : s.external.current = some pid1)
    (ran : Syscalls.execute s.external 2 raw answers cpu = .ok r) :
    r.kernel.tasks = s.external.tasks ∧
      (NoGatePipes s → NoGatePipes {s with external := r.kernel}) := by
  suffices walked : (r.kernel.tasks = s.external.tasks ∧ r.kernel.current = some pid1 ∧
      (NoGatePipes s → NoGatePipes {s with external := r.kernel})) ∧ True from
    ⟨walked.1.1, walked.1.2.2⟩
  refine Walk.dispatch_rel
    (R := fun g => g.tasks = s.external.tasks ∧ g.current = some pid1 ∧
      (NoGatePipes s → NoGatePipes {s with external := g}))
    (post := fun _ => True)
    (handler := Handler.returning fun raw =>
      growingStacks (Open.execute (Open.Arguments.decode raw))) rfl (fun body => ?_)
    (fun held quiet => ⟨quiet.tasks.trans held.1, quiet.current.trans held.2.1,
      fun empty => pipeFree_quiet quiet (held.2.2 empty)⟩) ran
  obtain ⟨v, inner, _⟩ := Walk.returning_run body
  refine ⟨?_, trivial⟩
  refine Installs.retry_fields
    (P := fun g => g.tasks = s.external.tasks ∧ g.current = some pid1 ∧
      (NoGatePipes s → NoGatePipes {s with external := g}))
    (Q := fun g => g.tasks = s.external.tasks ∧ g.current = some pid1 ∧
      (NoGatePipes s → NoGatePipes {s with external := g}))
    (fun g id first count permissions kind held => ?_) (fun {ctx l w} held ran' => ?_)
    ⟨rfl, cur, id⟩ inner
  · have grown := Quiet.grow g id first count permissions kind
    exact ⟨grown.tasks.trans held.1, grown.current.trans held.2.1,
      fun empty => pipeFree_quiet grown (held.2.2 empty)⟩
  · obtain ⟨rs, choice, ⟨mid, read⟩, actual, _⟩ :=
      Files.open_run_effect (request := (Open.Arguments.decode raw).toRequest) ran'
    obtain ⟨_, t, curT, _, tableId, _, tab, _⟩ := Files.open_resources_of_ok read
    rw [actual]
    rcases effect_target choice with quiet | ⟨between, fd, target, quiet, plain, eq⟩
    · exact ⟨quiet.tasks.trans held.1, quiet.current.trans held.2.1,
        fun empty => pipeFree_quiet quiet (held.2.2 empty)⟩
    · rw [eq]
      have found : ctx.kernel.task? pid1 = some t := by
        simpa [KernelData.currentTask?, held.2.1] using curT
      have tabled : ctx.kernel.fileTable? t.fileTable = some rs.fileTable := by
        simpa [KernelData.currentFileTable?, KernelData.currentTask?, held.2.1, found] using tab
      have found' : between.task? pid1 = some t := by
        simpa only [KernelData.task?, quiet.tasks] using found
      have tabled' : between.fileTable? t.fileTable = some rs.fileTable := by
        simpa only [KernelData.fileTable?, quiet.tables] using tabled
      refine ⟨quiet.tasks.trans held.1, quiet.current.trans held.2.1, fun empty => ?_⟩
      intro n f got
      rw [tableId, descriptorFile?_installed s between found' tabled'] at got
      split at got
      · cases got
        exact plain
      · exact pipeFree_quiet quiet (held.2.2 empty) n f got

/-- `open` returns a value: it neither blocks nor exits. -/
theorem open_outcome {k : KernelData} {raw answers cpu r}
    (ran : Syscalls.execute k 2 raw answers cpu = .ok r) : ∃ v, r.outcome = .returns v := by
  have which : catalog.lookup 2 = some (Handler.returning fun raw =>
      growingStacks (Open.execute (Open.Arguments.decode raw))) := rfl
  obtain ⟨v, _, _, _, _, out, _, _⟩ := Files.dispatch_return which ran
  exact ⟨v, out⟩

/-- `pipe2` keeps the task table. -/
theorem pipe2_tasks {k : KernelData} {raw answers cpu r}
    (ran : Syscalls.execute k 293 raw answers cpu = .ok r) : r.kernel.tasks = k.tasks := by
  refine (Walk.dispatch_rel (R := fun g => g.tasks = k.tasks) (post := fun _ => True)
    (handler := Handler.returning fun raw =>
      growingStacks (Pipe.create raw.arg1 (raw.arg2.setWidth 32))) rfl (fun body => ?_)
    (fun held quiet => quiet.tasks.trans held) ran).1
  obtain ⟨v, inner, _⟩ := Walk.returning_run body
  refine ⟨?_, trivial⟩
  have piped := Installs.retry_fields (P := fun g => Quiet k g)
    (Q := fun g => Installs.PipedAt k g (raw.arg2.setWidth 32 &&& OpenFlags.O_CLOEXEC != 0))
    (fun g id start count permissions kind held =>
      held.trans (Quiet.grow g id start count permissions kind))
    (fun held ran => Installs.pipe_run_at _ _ held ran) (Quiet.refl _) inner
  rcases piped with quiet |
    ⟨mid, caller, table, limit, entry, rd, wr, f1, f2, id, pipes, quiet, _, _, _, _, _, _, eq⟩
  · exact quiet.tasks
  · rw [eq]
    exact quiet.tasks

/-- A reply to a pending call of PID 1 whose handler returns a value and keeps the task table
returns to user mode: the call the edge reports has a result. PID 1 has no signal pending, so
none is delivered on the way out. -/
theorem reply_returned {s u : KernelState} {answers es r v} (mi : MachineInv s)
    (call : KernelData.PendingSyscall s.external pid1)
    (out : r.outcome = .returns v) (tasks : r.kernel.tasks = s.external.tasks)
    (done : Engine.completeSyscall P s pid1 r = .next u es)
    {c : Call} (observed : (Edge.mk s (.reply answers) u es).call = some c) :
    c.result ≠ none := by
  obtain ⟨live, _⟩ := syscall_return_user out (fun t found =>
    mi.pid1.pid1Quiet.not_pending (by simpa only [KernelData.task?, tasks] using found)) done
  obtain ⟨task, found, user⟩ := Option.map_eq_some_iff.mp live
  obtain ⟨_, _, cur⟩ := ref_task call
  obtain ⟨ref, _, _, _, result⟩ := call_reply rfl observed
  have who : c.tid = pid1 := Option.some.inj ((ref_task ref).2.2.symm.trans cur)
  rw [result, who]
  simp [callValue, found, user]

end ProvableZdr.Gate.Proof.QuietRest
