import ProvableZdr.Gate.Proof.Machine.Quiet.ReplyInodes
import ProvableZdr.Gate.Proof.Machine.Quiet.WaitFootprint
import ProvableZdr.Gate.Proof.Machine.Quiet.SealedMmaps
import ProvableZdr.Gate.Proof.Machine.Quiet.SealedCpu
import ProvableZdr.Gate.Proof.Machine.Quiet.Handlers.MemoryInodes
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Reply
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Run
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Schedule
import ProvableZdr.Gate.LinuxLemmas.ExternalPipe

/-! # The footprint frame at a reached source

`FootprintFrame` is false for an arbitrary source. A resume whose saved RAX disagrees with its
blocked wait changes the open descriptions. `FootprintFrameReached` states the same three
conclusions for a source under the gate invariant.

It is the step-level lift over every decision. The handler-level facts are the catalog rows, one
premise per field of `HandlerTables` (`RowFrames`). `CatalogHandlerFrames` implies them
(`RowFrames.of_handlers`). Everything else is proved:

* `run`, `schedule`: the instruction's edits (`KernelFrame.run_edits`) and the switch's storage
  (`KernelFrame.schedule`) keep both tables. A fatal trap of a child group only stages its exit.
  The files come from `runFiles` and `scheduleFiles`.
* `reply`: at a reached state, a pending call's verdict is `allow` (`mi.seccomp`), so the reply
  runs the handler and then completes (`KernelFrame.reply`). The handler keeps what its row
  claims (`RowFrames.execute`, with the driver sweep idle on a kernel with no KVM object). The
  completion keeps the storage (`Stored`). The files come from `completeFiles`. A reply that
  advances an exit stage or starts a clone child has the full footprint `{}`.
* `resume`: `Retry.keptInodes` and `Retry.keptDescriptions`.
* `network`, `trigger`, `reapExternal`: their frames (`TtySteps`).

Init's survival on the handler's kernel is `handlerAlive`. `footprintProjections` takes the
source facts; `footprintFrameReached` (`SealedAfterInduction.lean`) gets them from `Invariant.sourceFacts`. -/

namespace ProvableZdr.Gate.Proof.Quiet
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls

/-- `FootprintFrame` at a reached source: an accepted step keeps the tables its footprint claims. -/
def FootprintFrameReached : Prop :=
  ∀ {h s w d u es}, Invariant installed h s w → Engine.step P s d = .next u es →
    FilePagesSealed s.external → VM.NoKvm s.external →
    (∃ t, u.external.task? pid1 = some t ∧ t.exitWork = none) →
    ((edgeFootprint ⟨s,d,u,es⟩).files = false → Files.InodeFrame s.external u.external) ∧
    ((edgeFootprint ⟨s,d,u,es⟩).pipes = false → u.external.pipes = s.external.pipes) ∧
    ((edgeFootprint ⟨s,d,u,es⟩).openFiles = false →
      u.external.openFiles.openFiles = s.external.openFiles.openFiles)

/-! ## The catalog rows -/

/-- One field of `HandlerTables` across the catalog. Every successful run of the handler of a row
whose footprint keeps `field` relates the kernels by `R`. The run starts from a sealed kernel with
no KVM object, and init is alive and not exiting on the kernel it returns. -/
def CatalogRows (field : Footprint → Bool) (R : KernelData → KernelData → Prop) : Prop :=
  ∀ (number : BitVec 64) (handler : Handler), catalog.lookup number = some handler →
    field (footprint number.toNat) = false →
    ∀ (raw : RawArguments) {ctx last : Context} {out}, (handler raw).run ctx = .ok (out, last) →
      FilePagesSealed ctx.kernel → VM.NoKvm ctx.kernel → Alive last.kernel → R ctx.kernel last.kernel

/-- Rows that keep the files keep the tree and the file bytes, and leave the pages sealed. -/
def FilesRows : Prop :=
  CatalogRows (·.files) (fun k u => Files.InodeFrame k u ∧ FilePagesSealed u)

/-- Rows that keep the pipes keep the pipe table. -/
def PipesRows : Prop := CatalogRows (·.pipes) (fun k u => u.pipes = k.pipes)

/-- Rows that keep the open descriptions keep the description table. -/
def OpenRows : Prop :=
  CatalogRows (·.openFiles) (fun k u => u.openFiles.openFiles = k.openFiles.openFiles)

/-- Rows that keep some table leave no KVM object, so the driver sweep after them is idle. -/
def KvmRows : Prop :=
  ∀ (number : BitVec 64) (handler : Handler), catalog.lookup number = some handler →
    footprint number.toNat ≠ {} →
    ∀ (raw : RawArguments) {ctx last : Context} {out}, (handler raw).run ctx = .ok (out, last) →
      FilePagesSealed ctx.kernel → VM.NoKvm ctx.kernel → Alive last.kernel → VM.NoKvm last.kernel

/-- The four fields of `HandlerTables`, across the catalog. -/
structure RowFrames : Prop where
  files : FilesRows
  pipes : PipesRows
  openFiles : OpenRows
  noKvm : KvmRows

/-- The census handler frames give every row: a row that claims a table is a census row
(`census_of_footprint`). -/
theorem RowFrames.of_handlers (all : CatalogHandlerFrames) : RowFrames := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro number handler found keep raw ctx last out ran sealed free alive
    have mem := census_of_footprint fun empty => absurd (empty ▸ keep) (by decide)
    exact ((all number handler mem found raw ran).tables sealed free alive).files keep
  · intro number handler found keep raw ctx last out ran sealed free alive
    have mem := census_of_footprint fun empty => absurd (empty ▸ keep) (by decide)
    exact ((all number handler mem found raw ran).tables sealed free alive).pipes keep
  · intro number handler found keep raw ctx last out ran sealed free alive
    have mem := census_of_footprint fun empty => absurd (empty ▸ keep) (by decide)
    exact ((all number handler mem found raw ran).tables sealed free alive).openFiles keep
  · intro number handler found nonempty raw ctx last out ran sealed free alive
    exact ((all number handler (census_of_footprint nonempty) found raw ran).tables sealed free alive).noKvm
      nonempty

theorem RowFrames.tables (rows : RowFrames) {number : BitVec 64} {handler : Handler}
    (found : catalog.lookup number = some handler) (raw : RawArguments) {ctx last : Context} {out}
    (ran : (handler raw).run ctx = .ok (out, last)) :
    FilePagesSealed ctx.kernel → VM.NoKvm ctx.kernel → Alive last.kernel →
      HandlerTables (footprint number.toNat) ctx.kernel last.kernel :=
  fun sealed free alive =>
    ⟨fun keep => rows.files number handler found keep raw ran sealed free alive,
      fun keep => rows.pipes number handler found keep raw ran sealed free alive,
      fun keep => rows.openFiles number handler found keep raw ran sealed free alive,
      fun nonempty => rows.noKvm number handler found nonempty raw ran sealed free alive⟩

/-- The driver sweep after a row that keeps some table is idle. -/
private theorem tables_driver {n : Nat} {k : KernelData} {ctx last : Context} {space : AddressSpaceId}
    (h : FilePagesSealed k → VM.NoKvm k → Alive ctx.kernel → HandlerTables (footprint n) k ctx.kernel)
    (ran : (Driver.releaseUnheld space).run ctx = .ok ((), last)) :
    FilePagesSealed k → VM.NoKvm k → Alive last.kernel → HandlerTables (footprint n) k last.kernel := by
  intro sealed free alive
  by_cases row : footprint n = {}
  · rw [row]
    exact ⟨by simp, by simp, by simp, by simp⟩
  · have same := Files.driver_tasks ran
    have mid := h sealed free (by simpa only [Alive, KernelData.task?, same] using alive)
    have skip := VM.releaseUnheld_run_of_allKvmReferenced space ctx (mid.noKvm row).allKvmReferenced
    change Kvm.releaseUnheld space ctx = _ at ran
    rw [skip] at ran
    cases ran
    exact mid

/-- The dispatch of a call: its catalog handler, then the driver sweep. -/
theorem RowFrames.execute (rows : RowFrames) {k nr raw answers cpu result}
    (ran : Syscalls.execute k nr raw answers cpu = .ok result) :
    FilePagesSealed k → VM.NoKvm k → Alive result.kernel →
      HandlerTables (footprint nr.toNat) k result.kernel := by
  unfold Syscalls.execute at ran
  cases route : catalog.lookup nr with
  | none => rw [route] at ran; contradiction
  | some handler =>
    rw [route] at ran
    obtain ⟨last, whole, kernel⟩ := Walk.runOutcome_ok ran
    rw [kernel]
    unfold withDriverReleaseOnReturn at whole
    obtain ⟨out, mid, body, tail⟩ := run_bind_ok whole
    have h := rows.tables route raw body
    dsimp only at tail
    split at tail
    · obtain ⟨_, ctx, read, release⟩ := run_bind_ok tail
      obtain ⟨rfl, _⟩ := run_getCurrentTask read
      obtain ⟨⟨⟩, after, sweep, done_⟩ := run_bind_ok release
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj done_)
      exact tables_driver h sweep
    · obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj tail)
      exact h

/-! ## The decisions -/

/-- Kept storage keeps both tables. -/
theorem stored_tables {k u : KernelData} (h : KernelFrame.Stored k u) :
    u.pipes = k.pipes ∧ u.openFiles = k.openFiles := by
  have pipes := congrArg KernelData.pipes h.fields
  have opened := congrArg KernelData.openFiles h.fields
  exact ⟨pipes, opened⟩

/-- An instruction's edits keep the pipe and description tables: a fatal trap of a child group
only stages the exit of its members. -/
theorem runEdits_tables {k u : KernelData} (edits : KernelFrame.RunEdits k u) :
    u.pipes = k.pipes ∧ u.openFiles = k.openFiles := by
  induction edits with
  | generated frame =>
    obtain ⟨_, eq | ⟨_, _, _, _, _, _, eq⟩⟩ := frame.changes <;> rw [eq] <;> exact ⟨rfl, rfl⟩
  | repair repaired =>
    unfold Attempt.repairWrite? at repaired
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at repaired
    obtain ⟨_, _, _, _, _, _, _, _, mid, copy, rfl⟩ := repaired
    unfold KernelData.copyFilePage at copy
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at copy
    obtain ⟨_, _, ⟨_, _⟩, _, rfl⟩ := copy
    exact ⟨rfl, rfl⟩
  | growth grow =>
    obtain ⟨_, _, task, start, count, perm, kind, _, _, rfl⟩ := growStack?_eq_some grow
    unfold StackGrowth.grow
    split <;> exact ⟨rfl, rfl⟩
  | syscall => exact ⟨rfl, rfl⟩
  | @groupExit k pid proc signal found child =>
    exact stored_tables (KernelFrame.Stored.groupExit k pid proc (.killed signal true) (k.threadsInOrder pid))
  | trans _ _ a b => exact ⟨b.1.trans a.1, b.2.trans a.2⟩

/-- The three projections of the footprint frame, for one edge. -/
abbrev Projections (s : KernelState) (d : Decision) (u : KernelState) (es : List Event) : Prop :=
  ((edgeFootprint ⟨s,d,u,es⟩).files = false → Files.InodeFrame s.external u.external) ∧
    ((edgeFootprint ⟨s,d,u,es⟩).pipes = false → u.external.pipes = s.external.pipes) ∧
    ((edgeFootprint ⟨s,d,u,es⟩).openFiles = false →
      u.external.openFiles.openFiles = s.external.openFiles.openFiles)

/-- An edge with the full footprint claims nothing. -/
theorem Projections.full {s d u es} (full : edgeFootprint ⟨s,d,u,es⟩ = {}) : Projections s d u es := by
  simp only [Projections, full]
  exact ⟨by simp, by simp, by simp⟩

/-- A reply at a reached state. -/
theorem replyProjections (rows : RowFrames) {h s w answers u es} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (step : Engine.step P s (.reply answers) = .next u es)
    (sealed : FilePagesSealed s.external) (free : VM.NoKvm s.external) :
    Projections s (.reply answers) u es := by
  have noCall {tid task} (found : s.external.task? tid = some task)
      (phase : task.phase.syscallEntry? = none) : s.external.pendingSyscall? tid = none := by
    cases hp : s.external.pendingSyscall? tid with
    | none => rfl
    | some c =>
      obtain ⟨_, f2, ph2⟩ := pendingSyscall_lookup c
      have same := Option.some.inj (found.symm.trans f2)
      rw [← same] at ph2
      rw [ph2] at phase
      cases phase
  cases KernelFrame.reply src.machine step with
  | @syscall tid call r pending ran done_ allowed kept ready noRestore init common forkRows
      openRows ordinaryStorage devices metadata writerSettings stored timers exec exitGroup after =>
    obtain ⟨cur, _, _⟩ := pendingSyscall_lookup call
    have fp : edgeFootprint ⟨s, .reply answers, u, es⟩ =
        footprint (Engine.syscallNumber call.entry.context).toNat := by
      simp [edgeFootprint, Edge.call, cur, pending]
    have t := rows.execute ran sealed free (handlerAlive inv src call pending ran)
    obtain ⟨upipes, uopen⟩ := stored_tables stored
    simp only [Projections, fp]
    refine ⟨fun keep => ?_, fun keep => upipes.trans (t.pipes keep),
      fun keep => (congrArg OpenFileTable.openFiles uopen).trans (t.openFiles keep)⟩
    obtain ⟨frame, sealedR⟩ := t.files keep
    have nonempty : footprint (Engine.syscallNumber call.entry.context).toNat ≠ {} := by
      intro eq; rw [eq] at keep; contradiction
    exact frame.trans ((completeFiles Handlers.memoryInodes cpuInodes done_) sealedR
      (t.noKvm nonempty)).1
  | @exit tid task work r current found phase ran done_ stage release notify stored timers
      outcome after =>
    apply Projections.full
    have none := noCall found (by rw [phase]; rfl)
    simp [edgeFootprint, Edge.call, current, none]
  | @start tid task ctx addr r current found phase ran done_ stores noStore started tasks groups
      stored timers rows' =>
    apply Projections.full
    have none := noCall found (by rw [phase]; rfl)
    simp [edgeFootprint, Edge.call, current, none]

/-- The footprint frame at a source with its source facts. -/
theorem footprintProjections (rows : RowFrames) {h s w d u es} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (step : Engine.step P s d = .next u es)
    (sealed : FilePagesSealed s.external) (free : VM.NoKvm s.external) : Projections s d u es := by
  have mi := src.machine
  cases d with
  | run i =>
    have e := runEdits_tables (KernelFrame.run_edits mi step)
    exact ⟨fun _ => (runFiles Handlers.memoryInodes cpuInodes step sealed free).1,
      fun _ => e.1, fun _ => congrArg OpenFileTable.openFiles e.2⟩
  | schedule tid =>
    have sw := KernelFrame.schedule mi step
    exact ⟨fun _ => (scheduleFiles Handlers.memoryInodes cpuInodes step sealed free).1,
      fun _ => (stored_tables sw.stored).1,
      fun _ => congrArg OpenFileTable.openFiles sw.rows.opened⟩
  | reply answers => exact replyProjections rows inv src step sealed free
  | resume tid answers =>
    refine ⟨fun keep => Retry.keptInodes Handlers.memoryInodes.stores Handlers.memoryInodes.growth
        step sealed free keep, fun keep => (Retry.keptDescriptions step free (.inl keep)).1,
      fun keep => congrArg OpenFileTable.openFiles (Retry.keptDescriptions step free (.inr keep)).2⟩
  | network sock event =>
    exact ⟨fun _ => (network_frame step).1.files, fun _ => (network_frame step).2,
      fun keep => by simp [edgeFootprint] at keep⟩
  | trigger file answers =>
    exact ⟨fun _ => (trigger_frame step).1.files, fun _ => (trigger_frame step).2,
      fun keep => by simp [edgeFootprint] at keep⟩
  | externalPipeEnd _ => external_pipe_end
  | reapExternal pid =>
    exact ⟨fun _ => (reapExternal_frame step).1.files, fun _ => (reapExternal_frame step).2.1,
      fun _ => (reapExternal_frame step).2.2⟩

end ProvableZdr.Gate.Proof.Quiet
