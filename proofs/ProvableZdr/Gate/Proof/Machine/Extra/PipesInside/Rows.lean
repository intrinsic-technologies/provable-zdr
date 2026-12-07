import ProvableZdr.Gate.Proof.Machine.Extra.PipesInside.Write
import ProvableZdr.Gate.Proof.Machine.Quiet.Handlers.PipeBufferVector
import ProvableZdr.Gate.Proof.Machine.Quiet.Handlers.PipeExec
import ProvableZdr.Gate.LinuxLemmas.ExternalPipe
import ProvableZdr.Gate.Proof.Machine.Quiet.Handlers.PipeBufferTransfer
import ProvableZdr.Gate.Proof.Machine.Quiet.Handlers.MmapFrame
import ProvableZdr.Gate.Proof.Machine.ProcessInstall
import ProvableZdr.Gate.Proof.Sub.CatalogFrames.PipesCatalog
import ProvableZdr.Gate.Proof.Sub.KfFields.SinkMiscRows
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Reply
import ProvableZdr.Gate.Proof.ReplyCatalogCases
import ProvableZdr.Gate.Proof.Machine.Quiet.Handlers.PipeBufferSteps
import ProvableZdr.Gate.Proof.Machine.Quiet.WaitFootprint
import ProvableZdr.Gate.Proof.Sub.KfFields.SinkDispatch
import ProvableZdr.Gate.Proof.Sub.KfFields.SinkResumeVsock
import ProvableZdr.Gate.Proof.Sub.KfFields.SinkResumeRead
import ProvableZdr.Gate.Contracts.Sink.ResumeEdge

/-! # `PipesInside` across every reply and resume

The census rows, completion and the retries, as for `ReadTail.PipeBuffersValid`. Rows whose
footprint keeps the pipes keep the table (`catalog_pipesEq`). The others are the transfers
(`read`, `write`, `readv`, `writev`), `pipe2`, and rows that only drop pipes (`close`, `dup2`,
`execve`, `exit_group`). The resume trace with the pipe table is `Sub.KfFields.SinkResume.trace_pipes`,
cloned here (`trace_pipes`, `started_ready`) so that the family does not import that module. -/

namespace ProvableZdr.Gate.Proof.Extra
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open Quiet.Handlers Sub.CatalogFrames Sub.KfFields
open ReadTail.PreservesBuffers (descriptor_bind writeExecute_cases writevExecute_cases)

namespace PreservesInside

theorem grow (k : KernelData) (id start count perm kind) :
    PreservesInside k (StackGrowth.grow k id start count perm kind) :=
  of_pipes (PipesEq.grow ..)

theorem create (addr : BitVec 64) (flags : BitVec 32) : Walk.Act PreservesInside (Pipe.create addr flags) := by
  intro ctx last out ran inside
  apply Procs.pipe_body_preserves (S := PipesInside) (owns := fun _ => True) addr flags
    (fun _ _ => trivial) ?_ ?_ ?_ inside ran
  · intro ptr bytes full c l v ok write
    exact ok.congr (SinkRead.from_run (R := PipesEq) (by repeat' hwalk) write)
  · rintro _ _ _ _ _ _ _ _ _ ok ⟨⟩
    exact ok
  · rintro id _ _ _ ok ⟨⟩
    exact ok.insert (p := {}) rfl

theorem dup2 (args : Files.Dup2.Arguments) : Walk.Act PreservesInside (Files.Dup2.execute args) := by
  intro ctx last _ ran inside
  rcases Installs.dup2_run args ran with same | ⟨_, _, _, _, _, _, same | ⟨_, _, rel⟩⟩
  · exact same ▸ inside
  · rw [same]; exact inside
  · exact PipesInside.of_sub (PipesSub.releaseOpenFileChecked rel) inside

set_option maxHeartbeats 2000000 in
theorem readExecute (args : Files.Read.Arguments) {ctx last : Context} {out : Outcome}
    (sockets : OnlyVsockSockets ctx.kernel)
    (ran : (Files.Read.execute args).run ctx = .ok (out, last)) : PreservesInside ctx.kernel last.kernel := by
  obtain ⟨table, space, d, c3, k3, tail⟩ := descriptor_bind (Transfers.run_get_bind ran)
  intro inside
  cases d with
  | none => cases tail; exact k3 ▸ inside
  | some d =>
    obtain ⟨choice, c4, checked, run⟩ := Walk.run_bind_ok tail
    have k4 := (Transfers.checkedRead _ _ _ _ checked).trans k3
    have before : PipesEq ctx.kernel c4.kernel := congrArg KernelData.pipes k4
    cases choice with
    | error _ => cases run; exact inside.congr before
    | ok access =>
      change (Files.FileOperations.read d space args.buffer args.count access).run c4 = _ at run
      unfold Files.FileOperations.read at run
      split at run <;> first
        | exact inside.congr (SinkRWArms.readFile _ _ _ _ before run)
        | exact inside.congr (SinkRWArms.readTty _ _ _ _ _ _ _ before run)
        | exact (inside.congr before).congr (SinkRWArms.eventfdRead _ _ _ _ _ run)
        | exact (inside.congr before).congr (SinkRWArms.timerfdRead _ _ _ _ _ run)
        | exact read _ _ _ _ _ run (inside.congr before)
        | (cases run; done)
        | skip
      all_goals first
        | (split at run
           · cases run; exact inside.congr before
           · exact (inside.congr before).congr (SinkRWArms.socketReceive_pipes _ _ (k4 ▸ sockets) run))
        | exact (inside.congr before).congr (SinkRead.from_run (R := PipesEq) (by repeat' hwalk) run)

private theorem regularReadv {kernel : KernelData} {table : FileTable}
    (d : Files.DescriptorContext kernel table) (space v c) :
    Quiet.Handlers.Walk.From PipesEq kernel (Files.Readv.executeFile d space v c) :=
  (privconst% ProvableZdr.Gate.Proof.Machine.Quiet.Handlers.PipeBufferVector
    ProvableZdr.Gate.Proof.ReadTail.PreservesBuffers.regularReadv) d space v c

private theorem socketVector (file : OpenFileId) (flags : BitVec 32) (addr : BitVec 64) (count : BitVec 32)
    (writing : Bool) {ctx last : Context} {out : Outcome} (sockets : OnlyVsockSockets ctx.kernel)
    (ready : Files.DeliveryReady ctx.kernel)
    (ran : (Socket.Transfer.vector file flags addr count writing).run ctx = .ok (out, last)) :
    PipesEq ctx.kernel last.kernel :=
  (privconst% ProvableZdr.Gate.Proof.Machine.Quiet.Handlers.PipeBufferVector
    ProvableZdr.Gate.Proof.ReadTail.PreservesBuffers.socketVector) file flags addr count writing sockets ready ran

set_option maxHeartbeats 2000000 in
theorem readvExecute (args : Files.Readv.Arguments) {ctx last : Context} {out : Outcome}
    (sockets : OnlyVsockSockets ctx.kernel) (ready : Files.DeliveryReady ctx.kernel)
    (ran : (Files.Readv.execute args).run ctx = .ok (out, last)) : PreservesInside ctx.kernel last.kernel := by
  obtain ⟨table, space, d, c3, k3, tail⟩ := descriptor_bind (Transfers.run_get_bind ran)
  intro inside
  cases d with
  | none => cases tail; exact k3 ▸ inside
  | some d =>
    obtain ⟨choice, c4, checked, run⟩ := Walk.run_bind_ok tail
    have k4 := (Transfers.checkedReadVector _ _ checked).trans k3
    have before : PipesEq ctx.kernel c4.kernel := congrArg KernelData.pipes k4
    cases choice with
    | error _ => cases run; exact inside.congr before
    | ok access =>
      change (Files.FileOperations.readv d space args.vector args.count).run c4 = _ at run
      unfold Files.FileOperations.readv at run
      split at run <;> first
        | exact inside.congr (Quiet.Handlers.Walk.From.map _ (regularReadv d _ _ _) before run)
        | exact vector _ _ _ _ _ false (k4 ▸ ready) run (inside.congr before)
        | exact (inside.congr before).congr (socketVector _ _ _ _ false (k4 ▸ sockets) (k4 ▸ ready) run)
        | (cases run; done)
        | exact (inside.congr before).congr (SinkRead.from_run (R := PipesEq) (by repeat' hwalk) run)

theorem writeExecute (args : Files.Write.Arguments) {ctx last : Context} {out : Outcome}
    (sockets : OnlyVsockSockets ctx.kernel) (ready : Files.DeliveryReady ctx.kernel)
    (ran : (Files.Write.execute args).run ctx = .ok (out, last)) : PreservesInside ctx.kernel last.kernel := by
  intro inside
  rcases writeExecute_cases args sockets ready ran with eq | ⟨mid, file, opened, id, equal, body⟩
  · exact inside.congr eq
  · exact write _ _ _ _ _ (equal ▸ ready) body (equal ▸ inside)

theorem writevExecute (args : Files.Writev.Arguments) {ctx last : Context} {out : Outcome}
    (sockets : OnlyVsockSockets ctx.kernel) (ready : Files.DeliveryReady ctx.kernel)
    (ran : (Files.Writev.execute args).run ctx = .ok (out, last)) : PreservesInside ctx.kernel last.kernel := by
  intro inside
  rcases writevExecute_cases args sockets ready ran with eq | ⟨mid, file, opened, id, equal, body⟩
  · exact inside.congr eq
  · exact vector _ _ _ _ _ true (equal ▸ ready) body (equal ▸ inside)

end PreservesInside

namespace PipesInside

/-- A result of dispatch on one syscall number in the gate census. -/
def ReplyRow (nr : BitVec 64) : Prop :=
  ∀ {s : KernelState} {raw answers cpu result}, MachineInv s →
    Syscalls.execute s.external nr raw answers cpu = .ok result →
    PreservesInside s.external result.kernel

theorem dispatch {nr : BitVec 64} {handler : Handler} (found : catalog.lookup nr = some handler)
    (row : ∀ {s : KernelState} (_mi : MachineInv s) (raw : RawArguments) {answers cpu last out},
      (handler raw).run {kernel := s.external, answers, cpu} = .ok (out, last) →
      PreservesInside s.external last.kernel) : ReplyRow nr := by
  intro s raw answers cpu result mi ran inside
  exact (SinkDispatch.dispatch (R := PipesInside) (post := fun _ => True) found
    (fun body => ⟨row mi raw body inside, trivial⟩) (fun ok eq _ => ok.congr eq) ran).1

private theorem from_act {nr : BitVec 64} {handler : Handler} (found : catalog.lookup nr = some handler)
    (row : ∀ raw, Walk.Act PreservesInside (handler raw)) : ReplyRow nr := by
  apply dispatch found
  intro s mi raw answers cpu last out ran
  exact row raw ran

theorem fixed {nr : BitVec 64} {handler : Handler} (found : catalog.lookup nr = some handler)
    (fixed : (Quiet.footprint nr.toNat).pipes = false) (done_ : nr.toNat ∉ pipesPending) : ReplyRow nr :=
  from_act found fun _ _ _ _ ran => PreservesInside.of_pipes (catalog_pipesEq _ _ found fixed done_ _ ran)

theorem openFile : ReplyRow 2 := from_act rfl fun _ =>
  act_returning (R := PreservesInside) (act_mono (R := PipesEq) (S := PreservesInside)
    (fun _ _ eq => PreservesInside.of_pipes eq) (pipes_growing (SinkMiscRows.open_act _)))

theorem closeFile : ReplyRow 3 := from_act rfl fun _ =>
  act_returning (R := PreservesInside) (fun {_ _ _} ran ok => PipesInside.of_sub (SinkWalk.close_sub _ ran) ok)

theorem mmap : ReplyRow 9 := from_act rfl fun _ => act_returning (R := PreservesInside) (fun {_ _ _} ran =>
  PreservesInside.of_pipes ((kept_mmapExecute _ ran).pipes (by decide)))

theorem dup2 : ReplyRow 33 := from_act rfl fun _ =>
  act_returning (R := PreservesInside) (PreservesInside.dup2 _)

theorem exitGroup : ReplyRow 231 := from_act rfl fun _ =>
  act_growing (R := PreservesInside) PreservesInside.grow (fun {c _ _} ran ok =>
    PipesInside.of_sub (PipeExit.Rows.group c.kernel _ (PipesSub.refl _) ran) ok)

theorem pipe2 : ReplyRow 293 := from_act rfl fun _ =>
  act_returning (R := PreservesInside)
    (act_growing (R := PreservesInside) PreservesInside.grow (PreservesInside.create _ _))

set_option quotPrecheck false in
theorem connect : ReplyRow 42 := by
  apply dispatch (rfl : catalog.lookup 42 = some _)
  intro s mi raw answers cpu last out ran
  apply PreservesInside.of_pipes
  exact (privconst% ProvableZdr.Gate.Proof.Sub.KfFields.SinkMiscRows
    ProvableZdr.Gate.Proof.Sub.KfFields.SinkMiscRows.growing)
    ((privconst% ProvableZdr.Gate.Proof.Sub.KfFields.SinkMiscRows
      ProvableZdr.Gate.Proof.Sub.KfFields.SinkMiscRows.connect_body) _) mi.sockets ran

theorem kill : ReplyRow 62 := by
  apply dispatch (rfl : catalog.lookup 62 = some _)
  intro s mi raw answers cpu last out ran
  have ready := Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions
  apply PreservesInside.of_pipes
  exact ((privconst% ProvableZdr.Gate.Proof.Sub.KfFields.SinkMiscRows
    ProvableZdr.Gate.Proof.Sub.KfFields.SinkMiscRows.KillRow.raw_keeps)
    (k0 := s.external) raw ⟨rfl, ready⟩ ran).1

/-- Stack-growth retries keep the pipe table and the source conditions of an I/O transfer. -/
theorem transfer {s : KernelState} {op : SysM Outcome} {answers cpu last out}
    (mi : MachineInv s)
    (body : ∀ {c l : Context} {v}, OnlyVsockSockets c.kernel → Files.DeliveryReady c.kernel →
      op.run c = .ok (v, l) → PreservesInside c.kernel l.kernel)
    (ran : (growingStacks op).run {kernel := s.external, answers, cpu} = .ok (out, last)) :
    PreservesInside s.external last.kernel := by
  intro inside
  let I (k : KernelData) := SinkRWRows.Grown s.external k ∧ Files.DeliveryReady k
  apply ProvableZdr.Gate.Proof.Walk.retry_exit (P := I) (Q := fun _ k => PipesInside k) _ _ _ ran
  · intro _ _ _ _ _ _ h
    exact ⟨h.1.grow _ _ _ _ _, SinkRWRows.ready_grow h.2 _ _ _ _ _⟩
  · intro c l value h run
    exact body h.1.sockets h.2 run (inside.congr h.1.pipes)
  · exact ⟨⟨rfl, rfl, rfl, rfl, rfl, mi.sockets⟩,
      Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions⟩

theorem read : ReplyRow 0 := by
  apply dispatch (rfl : catalog.lookup 0 = some _)
  intro s mi raw answers cpu last out ran
  exact transfer mi (fun sockets _ body => PreservesInside.readExecute _ sockets body) ran

theorem write : ReplyRow 1 := by
  apply dispatch (rfl : catalog.lookup 1 = some _)
  intro s mi raw answers cpu last out ran
  exact transfer mi (fun sockets ready body => PreservesInside.writeExecute _ sockets ready body) ran

theorem readv : ReplyRow 19 := by
  apply dispatch (rfl : catalog.lookup 19 = some _)
  intro s mi raw answers cpu last out ran
  exact transfer mi (fun sockets ready body => PreservesInside.readvExecute _ sockets ready body) ran

theorem writev : ReplyRow 20 := by
  apply dispatch (rfl : catalog.lookup 20 = some _)
  intro s mi raw answers cpu last out ran
  exact transfer mi (fun sockets ready body => PreservesInside.writevExecute _ sockets ready body) ran

theorem execve : ReplyRow 59 := by
  apply dispatch (rfl : catalog.lookup 59 = some _)
  intro s mi raw answers cpu last out ran
  exact transfer mi (fun _ _ body inside => PipesInside.of_sub (ExecRows.execveExecute raw body) inside) ran

set_option maxHeartbeats 2500000 in
private theorem census (nr : BitVec 64) (member : nr.toNat ∈ gateReplyNumbers) : ReplyRow nr := by
  suffices ∀ n ∈ gateReplyNumbers, ReplyRow (BitVec.ofNat 64 n) by
    intro s raw answers cpu r mi ran
    exact this nr.toNat member mi (by simpa using ran)
  intro n mem
  simp only [gateReplyNumbers, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact @PipesInside.read
  · exact @PipesInside.write
  · exact @PipesInside.openFile
  · exact @PipesInside.closeFile
  · apply fixed rfl <;> decide
  · exact @PipesInside.mmap
  · apply fixed rfl <;> decide
  · apply fixed rfl <;> decide
  · apply fixed rfl <;> decide
  · apply fixed rfl <;> decide
  · exact @PipesInside.readv
  · exact @PipesInside.writev
  · exact @PipesInside.dup2
  · apply fixed rfl <;> decide
  · apply fixed rfl <;> decide
  · exact @PipesInside.connect
  · apply fixed rfl <;> decide
  · exact @PipesInside.execve
  · apply fixed rfl <;> decide
  · exact @PipesInside.kill
  · apply fixed rfl <;> decide
  · apply fixed rfl <;> decide
  · apply fixed rfl <;> decide
  · apply fixed rfl <;> decide
  · apply fixed rfl <;> decide
  · apply fixed rfl <;> decide
  · exact @PipesInside.exitGroup
  · exact @PipesInside.pipe2
  · apply fixed rfl <;> decide
  · apply fixed rfl <;> decide

private theorem growing {k u : KernelData} (growth : KernelFrame.Grows k u) : u.pipes = k.pipes := by
  induction growth with
  | refl => rfl
  | grow _ _ _ _ _ _ ih =>
    unfold StackGrowth.grow
    split <;> exact ih

private theorem stored_pipes {k u : KernelData} (kept : KernelFrame.Stored k u) : u.pipes = k.pipes := by
  have equal := congrArg KernelData.pipes kept.fields
  exact equal

/-- Completion keeps the table. A reply to an exiting task can release pipes, and a reply to a
starting task only grows the stack and performs the TID store. -/
theorem reply {s u : KernelState} {answers es} (mi : MachineInv s)
    (step : Engine.step P s (.reply answers) = .next u es) (inside : PipesInside s.external) :
    PipesInside u.external := by
  cases KernelFrame.reply mi step with
  | syscall call result pending ran done_ allowed _ _ _ _ _ _ _ _ _ _ _ stored =>
    exact (census _ allowed mi ran inside).congr (stored_pipes stored)
  | exit result current found phase ran done_ stage release notify stored =>
    obtain ⟨last, body, kernel⟩ := ProvableZdr.Gate.Proof.Walk.runOutcome_ok ran
    have sub := PipeExit.Rows.advanceExit s.external _
      (ctx := {kernel := s.external, answers, cpu := Engine.cpuInfo P}) (PipesSub.refl _) body
    apply PipesInside.congr (stored_pipes stored)
    exact (PipesInside.of_sub sub inside).congr (congrArg KernelData.pipes kernel)
  | start current found phase ran done_ stores noStore started tasks groups stored =>
    obtain ⟨v, growth, edited⟩ := stores.edits
    exact ((inside.congr (growing growth)).congr (Sub.CatalogFrames.PipesEq.of_stores edited)).congr
      (stored_pipes stored)

/-- `Sub.KfFields.SinkResume.trace_pipes`: stack growth keeps the pipe table before the retry, and
the driver sweep keeps it after. -/
private theorem trace_pipes {k : KernelData} {tid : Tid} {answers cpu result}
    (ready : Files.DeliveryReady k) (sockets : OnlyVsockSockets k)
    (waits : ∀ task entry wait, k.task? tid = some task →
      task.phase = .blocked entry wait → GateWait wait)
    (ran : Syscalls.run k answers (Syscalls.resume tid) cpu = .ok result) :
    ∃ g m task entry wait, ProvableZdr.Gate.Proof.Quiet k g ∧ ProvableZdr.Gate.Proof.Quiet m result.kernel ∧
      PipesEq m result.kernel ∧ k.task? tid = some task ∧ task.phase = .blocked entry wait ∧
      ProvableZdr.Gate.Proof.Resume.RetryTrace g m tid task entry wait ∧ Contracts.Attempt.SameTables k g ∧
      g.pipes = k.pipes := by
  obtain ⟨v, last, body, kernel⟩ := ProvableZdr.Gate.Proof.Resume.run_value ran
  rw [kernel]
  unfold Syscalls.resume at body
  apply ProvableZdr.Gate.Proof.Installs.retry_fields (P := fun g => ProvableZdr.Gate.Proof.Quiet k g ∧
      OnlyVsockSockets g ∧ Contracts.Attempt.SameTables k g ∧ g.pipes = k.pipes)
    (Q := fun u => ∃ g m task entry wait, ProvableZdr.Gate.Proof.Quiet k g ∧ ProvableZdr.Gate.Proof.Quiet m u ∧
      PipesEq m u ∧ k.task? tid = some task ∧ task.phase = .blocked entry wait ∧
      ProvableZdr.Gate.Proof.Resume.RetryTrace g m tid task entry wait ∧ Contracts.Attempt.SameTables k g ∧
      g.pipes = k.pipes)
    _ _ ⟨.refl k, sockets, .refl _, rfl⟩ body
  · intro g id start count permissions kind held
    refine ⟨held.1.trans (ProvableZdr.Gate.Proof.Quiet.grow g id start count permissions kind), ?_,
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
    obtain ⟨_, mid, stepRan, tail⟩ := ProvableZdr.Gate.Proof.run_bind_ok tail
    have lookup : c.kernel.task? tid = k.task? tid := by
      simp only [KernelData.task?, held.1.tasks]
    obtain ⟨task, entry, wait, found, phase, _, _, trace⟩ :=
      ProvableZdr.Gate.Proof.Resume.resumeStep_trace ((Handled.of_quiet held.1).ready ready) held.2.1
        (fun t e w hit => waits t e w (lookup ▸ hit)) stepRan
    have tail := Transfers.run_get_bind tail
    split at tail
    · obtain ⟨_, last, sweep, fin⟩ := ProvableZdr.Gate.Proof.run_bind_ok tail
      cases fin
      exact ⟨_, _, _, _, _, held.1, ProvableZdr.Gate.Proof.Resume.Quiets.driver _ sweep,
        (SinkDispatch.driver_pipes sweep).1, lookup ▸ found, phase, trace, held.2.2.1, held.2.2.2⟩
    · cases tail
      exact ⟨_, _, _, _, _, held.1, .refl _, rfl, lookup ▸ found, phase, trace, held.2.2.1, held.2.2.2⟩

/-- `Sub.KfFields.SinkResume.started_ready`. -/
private theorem started_ready {k : KernelData} {tid : Tid} {task : Task} {entry : SyscallEntry}
    (found : k.task? tid = some task) (ready : Files.DeliveryReady k) :
    Files.DeliveryReady (ProvableZdr.Gate.Proof.Resume.started k tid task entry) := by
  refine ⟨ready.root, ?_, ready.actions⟩
  unfold ProvableZdr.Gate.Proof.Resume.started
  rw [task?_setTask]
  split
  · rename_i same
    have old := ready.init
    rw [← same, found] at old
    exact old
  · exact ready.init

set_option maxHeartbeats 1000000 in
private theorem interruptWrite (file : OpenFileId) (written : Nat) :
    Quiet.Handlers.Walk.Act Sub.CatalogFrames.PipesEq (Pipe.interruptWrite file written) := by
  apply Quiet.Handlers.Walk.Act.of_from
  intro k
  unfold Pipe.interruptWrite
  repeat' hwalk

/-- A retry may consume or append bytes. Recording its result and releasing held descriptions
keeps every pipe inside the model. -/
theorem resume {s u : KernelState} {tid answers events} (mi : MachineInv s)
    (step : Engine.step P s (.resume tid answers) = .next u events)
    (inside : PipesInside s.external) : PipesInside u.external := by
  obtain ⟨_, facts⟩ := mi.procs
  have ready := Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions
  obtain ⟨_, ran, kernel⟩ := Contracts.Sink.resume_run_result step
  obtain ⟨_, m, task, entry, wait, pre, _, pipesAfter, found, blocked, trace, _, pipesBefore⟩ :=
    trace_pipes ready mi.sockets (facts.waits tid) ran
  have gate := facts.waits tid task entry wait found blocked
  obtain @⟨op, ctx, mid, out, committed, es, chosen, start, body, record, release⟩ := trace
  have readyCtx : Files.DeliveryReady ctx.kernel := by
    rw [start]
    exact started_ready (by simpa only [KernelData.task?, pre.tasks] using found)
      ((Handled.of_quiet pre).ready ready)
  have before : PipesInside ctx.kernel := inside.congr (by rw [start]; exact pipesBefore)
  have finish (ok : PipesInside mid.kernel) : PipesInside u.external := by
    have same : committed.pipes = mid.kernel.pipes := by cases record <;> rfl
    apply PipesInside.congr (kernel ▸ pipesAfter)
    exact PipesInside.of_sub (PipesSub.releaseOpenFilesChecked release) (ok.congr same)
  cases wait with
  | pipeWrite f b n done | pipeWritev f bs n done =>
    apply finish
    cases chosen <;> rename_i eq <;> cases eq
    · exact before.congr (interruptWrite _ _ body)
    · exact PreservesInside.resumeWrite _ _ _ _ readyCtx body before
  | pipeRead _ _ _ | pipeReadv _ _ _ =>
    apply finish
    cases chosen <;> rename_i eq <;> cases eq
    · exact before.congr (SinkResumeRead.interruptRead_pipes body)
    · exact PreservesInside.resumeRead _ _ _ body before
  | socket sw =>
    apply finish
    cases sw with
    | vsock vw =>
      cases vw with
      | connect _ =>
        cases chosen <;> rename_i eq <;> cases eq <;>
          exact before.congr (SinkResumeVsock.pe_resumeConnect _ _ body)
      | send _ | receive _ =>
        cases chosen <;> rename_i eq <;> cases eq <;>
          exact before.congr (SinkResumeVsock.resumeTransfer _ _ _ readyCtx body).2
  | child _ _ _ | pause | sleep _ =>
    apply inside.congr
    exact (Quiet.Retry.keptDescriptions step mi.pid1.noKvm
      (.inl (by simp only [Quiet.edgeFootprint, found, Option.bind_some, Task.heldWait, blocked]; rfl))).1
  | _ => exact gate.elim

end PipesInside
end ProvableZdr.Gate.Proof.Extra
