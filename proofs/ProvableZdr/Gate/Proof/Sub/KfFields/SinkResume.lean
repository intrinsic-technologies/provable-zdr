import ProvableZdr.Gate.Proof.Sub.KfFields.SinkDispatch
import ProvableZdr.Gate.Proof.Sub.KfFields.SinkResumeVsock
import ProvableZdr.Gate.Proof.Sub.KfFields.SinkResumeRead
import ProvableZdr.Gate.Proof.Sub.KfChild.ReadPositiveResume
import ProvableZdr.Gate.Proof.Machine.Quiet.WaitFootprint
import ProvableZdr.Gate.Contracts.Sink.ResumeEdge

/-! # A resume of PID 1 keeps the sink

`Syscalls.resume pid1` grows stacks, runs one step of PID 1's blocked call as the current task,
records its outcome, releases the descriptions the wait held, and sweeps the drivers
(`trace_pipes`: the stack growth and the sweep keep the pipe table, the release drops pipes only).
By the wait's kind (`GateWait`):

- `pause`, a sleep and a `wait4` wait keep the pipe table (`Quiet.Retry.keptDescriptions`);
- an AF_VSOCK connect, send or receive keeps the pipe table (`SinkResumeVsock`);
- a pipe write is call 1 on a pipe (`KernelStop.ParentWaitArgs`): excluded; a vector write is
  call 20, which PID 1 does not make;
- a pipe read is call 0 on a pipe: its interrupt step keeps the pipe table, and its retry keeps the
  sink's bytes or consumes from a nonempty pipe and returns a positive count below `maxRwCount`
  (`KernelStop.waitArgs`), which parks PID 1 with that count: excluded. -/

namespace ProvableZdr.Gate.Proof.Sub.KfFields.SinkResume
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs
open ProvableZdr.Gate.Proof.Sub.CatalogFrames
open SinkDispatch (KeepB)

/-- The monitor rejects these resumes of PID 1 while a child is outstanding: a write to a pipe, or a
read of a pipe that returns a nonnegative value. -/
def Excluded (e : Edge) : Prop :=
  ∃ c f id, e.call = some c ∧ e.callFile c = some f ∧ f.target = .pipe id ∧
    (c.nr = 1 ∨ (c.nr = 0 ∧ ∃ n, c.result = some n ∧ 0 ≤ n))

/-- `resume_trace_full` with the pipe table: stack growth keeps it before the retry, and the
driver sweep keeps it after. -/
theorem trace_pipes {k : KernelData} {tid : Tid} {answers cpu result}
    (ready : Files.DeliveryReady k) (sockets : OnlyVsockSockets k)
    (waits : ∀ task entry wait, k.task? tid = some task →
      task.phase = .blocked entry wait → GateWait wait)
    (ran : Syscalls.run k answers (Syscalls.resume tid) cpu = .ok result) :
    ∃ g m task entry wait, Quiet k g ∧ Quiet m result.kernel ∧ PipesEq m result.kernel ∧
      k.task? tid = some task ∧ task.phase = .blocked entry wait ∧
      Resume.RetryTrace g m tid task entry wait ∧ Contracts.Attempt.SameTables k g ∧ g.pipes = k.pipes := by
  obtain ⟨v, last, body, kernel⟩ := Resume.run_value ran
  rw [kernel]
  unfold Syscalls.resume at body
  apply Installs.retry_fields (P := fun g => Quiet k g ∧ OnlyVsockSockets g ∧
      Contracts.Attempt.SameTables k g ∧ g.pipes = k.pipes)
    (Q := fun u => ∃ g m task entry wait, Quiet k g ∧ Quiet m u ∧ PipesEq m u ∧
      k.task? tid = some task ∧ task.phase = .blocked entry wait ∧
      Resume.RetryTrace g m tid task entry wait ∧ Contracts.Attempt.SameTables k g ∧ g.pipes = k.pipes)
    _ _ ⟨.refl k, sockets, .refl _, rfl⟩ body
  · intro g id start count permissions kind held
    refine ⟨held.1.trans (Quiet.grow g id start count permissions kind), ?_,
      held.2.2.1.trans (Contracts.Attempt.sameTables_grow ..), ?_⟩
    · unfold StackGrowth.grow
      split <;> exact held.2.1
    · have same := held.2.2.2
      unfold StackGrowth.grow
      split <;> exact same
  · intro c last value held ran
    unfold Syscalls.withDriverReleaseOnCompletion at ran
    have tail := Transfers.run_get_bind ran
    split at tail
    rotate_left
    · cases tail
    obtain ⟨_, mid, stepRan, tail⟩ := run_bind_ok tail
    have lookup : c.kernel.task? tid = k.task? tid := by
      simp only [KernelData.task?, held.1.tasks]
    obtain ⟨task, entry, wait, found, phase, _, _, trace⟩ :=
      Resume.resumeStep_trace ((Handled.of_quiet held.1).ready ready) held.2.1
        (fun t e w hit => waits t e w (lookup ▸ hit)) stepRan
    have tail := Transfers.run_get_bind tail
    split at tail
    · obtain ⟨_, last, sweep, fin⟩ := run_bind_ok tail
      cases fin
      exact ⟨_, _, _, _, _, held.1, Resume.Quiets.driver _ sweep, (SinkDispatch.driver_pipes sweep).1,
        lookup ▸ found, phase, trace, held.2.2.1, held.2.2.2⟩
    · cases tail
      exact ⟨_, _, _, _, _, held.1, .refl _, rfl, lookup ▸ found, phase, trace, held.2.2.1, held.2.2.2⟩

/-- The started kernel of a ready kernel is ready (`Resume.started_ready`). -/
theorem started_ready {k : KernelData} {tid : Tid} {task : Task} {entry : SyscallEntry}
    (found : k.task? tid = some task) (ready : Files.DeliveryReady k) :
    Files.DeliveryReady (Resume.started k tid task entry) := by
  refine ⟨ready.root, ?_, ready.actions⟩
  unfold Resume.started
  rw [task?_setTask]
  split
  · rename_i same
    have old := ready.init
    rw [← same, found] at old
    exact old
  · exact ready.init

theorem keepB_pipes_left {sink : PipeId} {k k' u : KernelData} (h : KeepB sink k' u)
    (same : k'.pipes = k.pipes) : KeepB sink k u := by
  rcases h with h | h
  · left; rw [h]; unfold SinkRead.bytesOf KernelData.pipe?; rw [same]
  · exact .inr h

theorem fourth_ne {n : Nat} (lt : n ≤ Syscalls.Files.maxRwCount) : n < 2^63 :=
  Nat.lt_of_le_of_lt lt (by unfold Syscalls.Files.maxRwCount; decide)

set_option maxHeartbeats 8000000 in
/-- A resume of PID 1 keeps the sink's bytes, or is an excluded call. `stop` supplies the
arguments PID 1's blocked call retains (`KernelStop.blocked`). -/
theorem resume_row {h : List Edge} {s u : KernelState} {answers : List Syscalls.Answer} {es : List Event}
    (mi : MachineInv s) (sink : PipeId)
    (allowed : ∀ c, (Edge.mk s (.resume pid1 answers) u es).call = some c →
      c.nr ∈ [0,1,2,3,9,16,34,41,42,57,61,62,228,230,293,318])
    (step : Engine.step P s (.resume pid1 answers) = .next u es)
    (stop : Extra.KernelStop h s) :
    KeepB sink s.external u.external ∨ Excluded ⟨s, .resume pid1 answers, u, es⟩ := by
  obtain ⟨_, facts⟩ := mi.procs
  have ready := Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions
  obtain ⟨r, ran, kernel⟩ := Contracts.Sink.resume_run_result step
  obtain ⟨g, m, task, entry, wait, pre, post, postPipes, found, phase, trace, same, gpipes⟩ :=
    trace_pipes ready mi.sockets (fun t e w => facts.waits pid1 t e w) ran
  have gate := facts.waits pid1 task entry wait found phase
  have pargs := stop.pid1WaitArgs found phase
  have wargs := (stop.blocked pid1 task entry wait found phase (.inl rfl)).1
  have callEq : (Edge.mk s (.resume pid1 answers) u es).call = some ⟨pid1,
      (Engine.syscallNumber entry.context).toNat, Engine.syscallArguments entry.context,
      (Contracts.Attempt.callValue u pid1).map BitVec.toInt⟩ := by
    unfold Edge.call
    simp only [found, phase, Option.bind_eq_bind, Option.bind_some]
    first
      | rfl
      | simp [Contracts.Attempt.callValue]
  have nrIn := allowed _ callEq
  have fileOf : ∀ c, (Edge.mk s (.resume pid1 answers) u es).callFile c =
      wait.references.head?.bind (fun h => s.external.openFiles.openFiles.get? h) := by
    intro c
    simp only [Edge.callFile, found, Task.heldWait, phase, Option.bind_eq_bind, Option.bind_some]
  have readyG : Files.DeliveryReady g := (Handled.of_quiet pre).ready ready
  have foundG : g.task? pid1 = some task := by
    simp only [KernelData.task?, pre.tasks]; exact found
  obtain @⟨body, cx, mid, out, committed, es', chosen, start, bran, recorded, released⟩ := trace
  have readyCx : Files.DeliveryReady cx.kernel := by
    rw [start]; exact started_ready foundG readyG
  have cxPipes : cx.kernel.pipes = s.external.pipes := by rw [start]; exact gpipes
  have cxFiles : cx.kernel.openFiles = s.external.openFiles := by rw [start]; exact same.openFiles
  have cxCur : cx.kernel.current = some pid1 := by rw [start]; rfl
  have lift : KeepB sink cx.kernel mid.kernel → KeepB sink s.external u.external := by
    intro keep
    have recPipes : committed.pipes = mid.kernel.pipes := by cases recorded <;> rfl
    have rel := SinkRelease.releaseOpenFilesChecked released
    have k1 : KeepB sink cx.kernel m :=
      keep.then_sub (SinkWalk.SinkSub.of_sub ((SinkRelease.PipesSub.of_eq recPipes).trans rel))
    rw [kernel]
    exact (keepB_pipes_left k1 cxPipes).then_eq postPipes
  cases wait with
  | pause =>
    exact .inl (KeepB.of_eq (Quiet.Retry.keptDescriptions step mi.pid1.noKvm
      (.inl (by simp only [Quiet.edgeFootprint, found, Option.bind_some, Task.heldWait, phase]; rfl))).1)
  | sleep _ =>
    exact .inl (KeepB.of_eq (Quiet.Retry.keptDescriptions step mi.pid1.noKvm
      (.inl (by simp only [Quiet.edgeFootprint, found, Option.bind_some, Task.heldWait, phase]; rfl))).1)
  | child _ _ _ =>
    exact .inl (KeepB.of_eq (Quiet.Retry.keptDescriptions step mi.pid1.noKvm
      (.inl (by simp only [Quiet.edgeFootprint, found, Option.bind_some, Task.heldWait, phase]; rfl))).1)
  | pipeWritev f bs n d =>
    exfalso
    have nr : Engine.syscallNumber entry.context = 20 := pargs
    rw [nr] at nrIn
    have bad : BitVec.toNat (20 : BitVec 64) ∈ ([0,1,2,3,9,16,34,41,42,57,61,62,228,230,293,318] : List Nat) :=
      nrIn
    revert bad
    decide
  | pipeWrite f b n d =>
    have nr : Engine.syscallNumber entry.context = 1 := pargs
    have opened : ∃ opened id, cx.kernel.openFiles.openFiles.get? f = some opened ∧
        opened.target = .pipe id := by
      cases chosen with
      | interrupt eq =>
        cases eq
        unfold Syscalls.Pipe.interruptWrite at bran
        obtain ⟨opened, id, openedAt, target, -⟩ := SinkResumeRead.getPipe_bind bran
        exact ⟨opened, id, openedAt, target⟩
      | retry eq =>
        cases eq
        unfold Syscalls.Pipe.resumeWrite at bran
        obtain ⟨opened, id, openedAt, target, -⟩ := SinkResumeRead.getPipe_bind bran
        exact ⟨opened, id, openedAt, target⟩
      | signal eq => cases eq
    obtain ⟨opened, id, openedAt, target⟩ := opened
    refine .inr ⟨_, opened, id, callEq, ?_, target, .inl ?_⟩
    · rw [fileOf]
      simp only [Wait.references, List.head?_cons, Option.bind_some]
      rw [← cxFiles]
      exact openedAt
    · show (Engine.syscallNumber entry.context).toNat = 1
      rw [nr]; rfl
  | pipeRead f b n =>
    have nr : Engine.syscallNumber entry.context = 0 := pargs.1
    have bound : n ≤ Syscalls.Files.maxRwCount := by simpa only [Nat.zero_add] using wargs.1
    cases chosen with
    | interrupt eq =>
      cases eq
      exact .inl (lift (KeepB.of_eq (SinkResumeRead.interruptRead_pipes bran)))
    | signal eq => cases eq
    | retry eq =>
      cases eq
      have bran0 := bran
      unfold Syscalls.Pipe.resumeRead at bran
      obtain ⟨opened, id, openedAt, target, rp⟩ := SinkResumeRead.getPipe_bind bran
      rcases SinkResumeRead.readPass_keep sink f opened id _ n false rp with
        keep | ⟨⟨n', pos, le, outEq⟩, q, live, nonempty⟩
      · exact .inl (lift keep)
      · obtain ⟨v, _, _, cur⟩ := KfChild.resume_read_value openedAt target live nonempty bound bran0
        subst outEq
        have lt : n' < 2^63 := fourth_ne (Nat.le_trans le bound)
        cases recorded with
        | returns tid task0 val sel hit =>
          have tidEq : tid = pid1 := Option.some.inj (sel.symm.trans (cur.trans cxCur))
          subst tidEq
          have rows := Extra.KernelStop.tasks_after_release released
          have atU : u.external.task? pid1 =
              some (Resume.returnedTask task0 entry (.pipeRead f b n) (BitVec.ofNat 64 n')) := by
            rw [kernel]
            change r.kernel.tasks.get? pid1 = _
            rw [post.tasks, rows]
            change ((mid.kernel.setTask pid1 _).task? pid1) = _
            simp [task?_setTask]
          refine .inr ⟨_, opened, id, callEq, ?_, target, .inr ⟨?_, (BitVec.ofNat 64 n').toInt, ?_,
            SinkResumeRead.toInt_nonneg lt⟩⟩
          · rw [fileOf]
            simp only [Wait.references, List.head?_cons, Option.bind_some]
            rw [← cxFiles]
            exact openedAt
          · show (Engine.syscallNumber entry.context).toNat = 0
            rw [nr]; rfl
          · show (Contracts.Attempt.callValue u pid1).map BitVec.toInt = some _
            simp [Contracts.Attempt.callValue, atU, Resume.returnedTask, SinkResumeRead.restart_none lt,
              Contracts.Attempt.complete_rax]
  | pipeReadv => exact pargs.elim
  | socket sw =>
    cases sw with
    | vsock vw =>
      cases vw with
      | connect file =>
        cases chosen <;> rename_i eq <;> cases eq <;>
          exact .inl (lift (KeepB.of_eq (SinkResumeVsock.pe_resumeConnect _ _ bran)))
      | send it =>
        cases chosen <;> rename_i eq <;> cases eq <;>
          exact .inl (lift (KeepB.of_eq (SinkResumeVsock.resumeTransfer _ _ _ readyCx bran).2))
      | receive it =>
        cases chosen <;> rename_i eq <;> cases eq <;>
          exact .inl (lift (KeepB.of_eq (SinkResumeVsock.resumeTransfer _ _ _ readyCx bran).2))
  | _ => exact gate.elim

end ProvableZdr.Gate.Proof.Sub.KfFields.SinkResume
