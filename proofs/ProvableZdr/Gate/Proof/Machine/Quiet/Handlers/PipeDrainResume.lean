import ProvableZdr.Gate.Proof.Machine.Quiet.Handlers.PipeDrainCatalog
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Calls

namespace ProvableZdr.Gate.Proof.Quiet.Handlers.PipeReadDrain
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open Sub.KfFields Sub.CatalogFrames ReadTail

def Witness (e : Edge) (id : PipeId) : Prop :=
  ∃ (c : Call) (file : OpenFile) (n : Int), e.call = some c ∧ (c.nr = 0 ∨ c.nr = 19) ∧
    e.callFile c = some file ∧ file.target = .pipe id ∧ c.result = some n ∧ 0 < n

private theorem parent_wait {h s tid task entry wait} (src : SourceFacts h s)
    (safe : Llama2c.PrefixConfined engineElf) (found : s.external.task? tid = some task)
    (phase : task.phase = .blocked entry wait)
    (reader : (∃ f b n, wait = .pipeRead f b n) ∨ ∃ f bs n, wait = .pipeReadv f bs n) : tid = pid1 := by
  apply Classical.byContradiction
  intro child
  by_cases engine : childExecutable s tid = some 4
  · exact src.extra.replay.noWaiting safe child found engine entry (.inl ⟨wait, phase⟩)
  obtain ⟨_, _, waitChild, _⟩ := src.extra.stop.blocked _ _ _ _ found phase (.inr engine)
  rcases waitChild child with ⟨_, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ <;>
    rcases reader with ⟨_, _, _, eq⟩ | ⟨_, _, _, eq⟩ <;> cases eq

/-- A held pipe row after the release has the very same queue as the recorded retry result. -/
private theorem after_release {k u : KernelData} {id} (sub : SinkRelease.PipesSub k u)
    (live : u.pipe? id ≠ none) : pbytes u id = pbytes k id := by
  cases row : u.pipe? id with
  | none => exact (live row).elim
  | some p => exact SinkRead.bytesOf_of_pipe (row.trans (sub id p row).symm)

theorem resume_witness {h s u tid answers es} (safe : Llama2c.PrefixConfined engineElf) (src : SourceFacts h s)
    (valid : PipeBuffersValid s.external) (step : Engine.step P s (.resume tid answers) = .next u es)
    (id : PipeId) (nonempty : pbytes s.external id ≠ []) (empty : pbytes u.external id = [])
    (live : u.external.pipe? id ≠ none) : Witness ⟨s, .resume tid answers, u, es⟩ id := by
  let mi := src.machine
  obtain ⟨_, facts⟩ := mi.procs
  have ready := Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions
  obtain ⟨r, ran, kernel⟩ := Contracts.Sink.resume_run_result step
  obtain ⟨g, m, task, entry, wait, pre, post, pipesAfter, found, blocked, trace, tables, pipesBefore⟩ :=
    SinkResume.trace_pipes ready mi.sockets (facts.waits tid) ran
  have gate := facts.waits tid task entry wait found blocked
  have callEq : (Edge.mk s (.resume tid answers) u es).call = some ⟨tid, (Engine.syscallNumber entry.context).toNat,
      Engine.syscallArguments entry.context, (Contracts.Attempt.callValue u tid).map BitVec.toInt⟩ := by
    unfold Edge.call
    simp only [found, blocked, Option.bind_eq_bind, Option.bind_some]
    rfl
  obtain @⟨op, ctx, mid, out, committed, events, chosen, start, body, record, release⟩ := trace
  have readyCtx : Files.DeliveryReady ctx.kernel := by
    rw [start]
    exact SinkResume.started_ready (by simpa only [KernelData.task?, pre.tasks] using found)
      ((Handled.of_quiet pre).ready ready)
  have before : ctx.kernel.pipes = s.external.pipes := by rw [start]; exact pipesBefore
  have after : u.external.pipes = m.pipes := kernel ▸ pipesAfter
  have atM : m.pipe? id ≠ none := by simpa only [KernelData.pipe?, after] using live
  have midEq : pbytes u.external id = pbytes mid.kernel id := by
    rw [pbytes_congr after]
    have kept := after_release (SinkRelease.releaseOpenFilesChecked release) atM
    have recPipes : committed.pipes = mid.kernel.pipes := by cases record <;> rfl
    exact kept.trans (pbytes_congr recPipes id)
  have nz : pbytes ctx.kernel id ≠ [] := by rwa [pbytes_congr before]
  have ez : pbytes mid.kernel id = [] := midEq.symm.trans empty
  have changed : Changed id ctx.kernel mid.kernel := fun eq => nz (eq.symm.trans ez)
  have same (eq : PipesEq ctx.kernel mid.kernel) : False := changed (pbytes_congr eq id)
  have stepSame (eq : PipesEq s.external u.external) : False := nonempty ((pbytes_congr eq id).symm.trans empty)
  cases wait with
  | pipeRead f b n =>
    obtain rfl := parent_wait src safe found blocked (.inl ⟨_, _, _, rfl⟩)
    have num := (src.extra.stop.pid1WaitArgs found blocked).1
    have bound : n ≤ Files.maxRwCount := by
      simpa only [Nat.zero_add] using (src.extra.stop.blocked _ _ _ _ found blocked (.inl rfl)).1.1
    cases chosen with
    | interrupt eq => cases eq; exact (same (SinkResumeRead.interruptRead_pipes body)).elim
    | signal eq => cases eq
    | retry eq =>
      cases eq
      obtain ⟨opened, row, target, ⟨count, pos, small, outEq⟩, _⟩ := resume _ _ _ bound body changed
      cases atPipe : ctx.kernel.pipe? id with
      | none => exact (nz (by simp [pbytes, atPipe])).elim
      | some pipe =>
        have notEmpty : pipe.isEmpty = false := by
          cases bs : pipe.buffers with
          | nil => exact (nz (by simp [pbytes, atPipe, bs])).elim
          | cons _ _ => simp [LinuxUser.Pipe.isEmpty, bs]
        obtain ⟨_, _, _, cur⟩ := Sub.KfChild.resume_read_value row target atPipe notEmpty bound body
        subst outEq
        cases record with
        | returns actor new value selected atRow =>
          -- ChildResume reshape: `Recorded.returns` records the RetryTrace's own `entry` (5 binders).
          have sameActor : actor = pid1 := Option.some.inj (selected.symm.trans (cur.trans (by rw [start]; rfl)))
          subst sameActor
          have atU : u.external.task? pid1 =
              some (Resume.returnedTask new entry (.pipeRead f b n) (BitVec.ofNat 64 count)) := by
            rw [kernel]
            change r.kernel.tasks.get? pid1 = _
            rw [post.tasks, Extra.KernelStop.tasks_after_release release]
            change (mid.kernel.setTask pid1 _).task? pid1 = _
            simp [task?_setTask]
          refine ⟨_, opened, (BitVec.ofNat 64 count).toInt, callEq, .inl ?_, ?_, target, ?_, ?_⟩
          · show (Engine.syscallNumber entry.context).toNat = 0
            rw [num]; rfl
          · change (Edge.mk s (.resume pid1 answers) u es).callFile _ = some opened
            simp only [Edge.callFile, found, Task.heldWait, blocked, Wait.references, List.head?_cons,
              Option.bind_eq_bind, Option.bind_some]
            have files : ctx.kernel.openFiles = s.external.openFiles := by rw [start]; exact tables.openFiles
            rw [← files]; exact row
          · show (Contracts.Attempt.callValue u pid1).map BitVec.toInt = some _
            simp [Contracts.Attempt.callValue, atU, Resume.returnedTask, SinkResumeRead.restart_none small,
              Contracts.Attempt.complete_rax]
          · have nn : (BitVec.ofNat 64 count).toNat = count := Nat.mod_eq_of_lt (by omega)
            rw [BitVec.toInt_eq_toNat_of_lt (by rw [nn]; omega), nn]; omega
  | pipeReadv _ _ _ =>
    obtain rfl := parent_wait src safe found blocked (.inr ⟨_, _, _, rfl⟩)
    exact (src.extra.stop.pid1WaitArgs found blocked).elim
  | pipeWrite _ _ _ _ | pipeWritev _ _ _ _ =>
    cases chosen <;> rename_i eq <;> cases eq
    · exact (same ((privconst% ProvableZdr.Gate.Proof.Machine.Quiet.Handlers.PipeBufferResume
        ProvableZdr.Gate.Proof.ReadTail.PipeBuffersValid.interruptWrite) _ _ body)).elim
    · obtain ⟨suffix, append⟩ := PipeWriteQueue.resume_appends readyCtx (valid.congr before) body id
      exact (nz (List.append_eq_nil_iff.mp (append.trans ez)).1).elim
  | socket sw =>
    cases sw with
    | vsock vw =>
      cases vw with
      | connect _ =>
        cases chosen <;> rename_i eq <;> cases eq <;>
          exact (same (SinkResumeVsock.pe_resumeConnect _ _ body)).elim
      | send _ | receive _ =>
        cases chosen <;> rename_i eq <;> cases eq <;>
          exact (same (SinkResumeVsock.resumeTransfer _ _ _ readyCtx body).2).elim
  | child _ _ _ | pause | sleep _ =>
    exact (stepSame (Quiet.Retry.keptDescriptions step mi.pid1.noKvm
      (.inl (by simp only [Quiet.edgeFootprint, found, Option.bind_some, Task.heldWait, blocked]; rfl))).1).elim
  | _ => exact gate.elim

end ProvableZdr.Gate.Proof.Quiet.Handlers.PipeReadDrain
