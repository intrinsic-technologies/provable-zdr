import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.RetainedRows
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.SwitchExit

/-!
# An edit of PID 1's row and the clock

A resume of PID 1 out of its release sleep replaces PID 1's task row and the clock, and keeps
the processor and every other table (`Contracts.Reply.release_sleep_kernel`). The engine's next
source survives such an edit: its row, pipes, address spaces, files and descriptor tables are
unchanged, and none of the child relations reads the clock or another task's row.
-/

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserProofs LinuxUserProofs.EngineProjection
open LinuxUserProofs.Generated

theorem childExternal_edit {tid : Tid} {left right : PipeId} {file : FileId} {j s : KernelData} {T τ}
    (ext : ChildExternal tid left right (LiveFiles tid file) j s)
    (row : ({j with tasks := T, time := τ} : KernelData).task? tid = j.task? tid) :
    ChildExternal tid left right (LiveFiles tid file) {j with tasks := T, time := τ} s := by
  obtain ⟨⟨⟨minimum,guardGap,selected⟩,⟨jointAllocated,soloAllocated,aliases⟩,⟨t,table,atTask,atTable,alias⟩,soloFds⟩,
    jointSelected,soloSelected,phase,faultAddress,sink,⟨a,b,rho,l,r,pages⟩⟩ := ext
  have space : ({j with tasks := T, time := τ} : KernelData).currentSpace? = j.currentSpace? := by
    generalize hk : ({j with tasks := T, time := τ} : KernelData) = k at row
    have kc : k.current = j.current := by rw [← hk]
    have ks (id : AddressSpaceId) : k.space? id = j.space? id := by rw [← hk]; rfl
    simp only [KernelData.currentSpace?,KernelData.currentTask?,kc,jointSelected,Option.bind_some,row,ks]
  refine ⟨⟨⟨minimum,guardGap,fun jt st a b fj fs ma mb => selected jt st a b (row.symm.trans fj) fs ma mb⟩,
    ⟨jointAllocated,soloAllocated,fun fj fs ma mb fc sc => aliases (row.symm.trans fj) fs ma mb fc sc⟩,
    ⟨t,table,row.trans atTask,atTable,alias⟩,soloFds⟩,jointSelected,soloSelected,?_,?_,sink,
    ⟨a,b,rho,space.trans l,r,pages⟩⟩
  · rw [row]; exact phase
  · rw [row]; exact faultAddress

theorem profileEntry_edit {tid : Tid} {left right : PipeId} {file : FileId} {reads : Flags} {j s : KernelState} {T τ}
    (entry : ProfileEntry tid left right reads (LiveFiles tid file) j s)
    (row : ({j.external with tasks := T, time := τ} : KernelData).task? tid = j.external.task? tid) :
    ProfileEntry tid left right reads (LiveFiles tid file)
      {j with external := {j.external with tasks := T, time := τ}} s := by
  refine ⟨⟨entry.view,childExternal_edit (j := j.external) entry.ext row,entry.nip,entry.cr2,entry.ce,entry.user⟩,?_⟩
  show (({j.external with tasks := T, time := τ} : KernelData).task? tid).map Task.phase = some .user
  rw [row]
  exact entry.active

theorem openAgree_edit {tid : Tid} {j s : KernelData} {T τ} (agree : OpenAgree tid j s)
    (row : ({j with tasks := T, time := τ} : KernelData).task? tid = j.task? tid) :
    OpenAgree tid {j with tasks := T, time := τ} s :=
  agree.transport (fun t found => ⟨t,row.symm.trans found,rfl⟩) (fun t found => ⟨t,found,rfl⟩)
    (fun _ => rfl) (fun _ => rfl) (fun _ f found => ⟨f,found,rfl,rfl⟩) (fun _ f found => ⟨f,found,rfl,rfl⟩)

theorem parkedView_edit {j : KernelState} {T τ} {c : Child} {source sink : PipeId} {f : FileContents}
    (task : ({j.external with tasks := T, time := τ} : KernelData).task? c.tid = j.external.task? c.tid) :
    parkedView (engineSocketView {j with external := {j.external with tasks := T, time := τ}}) c source sink f =
      parkedView (engineSocketView j) c source sink f := by
  simp only [KernelData.task?] at task
  simp only [parkedView,parkedTables,engineSocketView,withoutNetworkObjects,KernelData.task?,task,
    KernelData.process?,KernelData.space?,KernelData.fileTable?,KernelData.fsContext?,KernelData.pipe?,
    KernelData.pipeHasReader,KernelData.pipeHasWriter]

/-- The walk relation survives the edit unless the engine is selected inside a syscall. -/
theorem editContext {run : ChildRun} {s solo : KernelState} {T τ}
    (row : ({s.external with tasks := T, time := τ} : KernelData).task? run.tid = s.external.task? run.tid)
    (notSys : ∀ e, s.external.current = some run.tid →
      (s.external.task? run.tid).map Task.phase ≠ some (.syscall e))
    (old : runSem run (engineSocketView s) solo) :
    runSem run (engineSocketView {s with external := {s.external with tasks := T, time := τ}}) solo := by
  cases old with
  | user entry files =>
    obtain ⟨j0,view,agree⟩ := files
    exact childSem_user (profileEntry_edit ((liveFiles_view_iff s).mp entry) row)
      (openAgree_edit (OpenAgree.view view agree) row)
  | syscall saved joint _ rel _ =>
    exact (notSys saved rel.ext.jointSelected joint).elim
  | @parked before parked gate c parent ctx template log f child other owned user away view controls frame boot
      ring valid entry files hostFacts cursor =>
    have own : ({s.external with tasks := T, time := τ} : KernelData).task? c.tid = s.external.task? c.tid := by
      rw [child]; exact row
    exact .parked child other owned user away ((parkedView_edit own).trans view) controls frame boot ring valid entry
      files hostFacts cursor
  | exited dying =>
    exact .exited fun t found => dying t (row.symm.trans found)

/-- An accepted resume finds the selected task neither inside a syscall nor trapped. -/
theorem resume_current_phase {s u : KernelState} {tid answers es}
    (step : Engine.step P s (.resume tid answers) = .next u es) {x : Tid} {t : Task}
    (cur : s.external.current = some x) (row : s.external.task? x = some t) :
    (∀ e, t.phase ≠ .syscall e) ∧ (∀ c, t.phase ≠ .trapped c) := by
  have task : s.external.currentTask? = some t := by simp [KernelData.currentTask?,cur,row]
  constructor
  · intro e ph
    simp [Engine.step,task,ph] at step
  · intro c ph
    simp [Engine.step,task,ph] at step

/-- Every next-source field but the paid-exit evidence survives the edit. -/
theorem editSource {run : ChildRun} {past : List Edge} {s solo : KernelState} {T τ}
    (src : NextSource run past s solo)
    (row : ({s.external with tasks := T, time := τ} : KernelData).task? run.tid = s.external.task? run.tid)
    (notSys : ∀ t e, s.external.current = some run.tid → s.external.task? run.tid = some t → t.phase ≠ .syscall e)
    (paid : ∀ last status, run.steps.getLast? = some last →
      past.flatMap Edge.events = run.steps.flatMap Edge.events ++ [.exit run.tid.toProcessId status] →
      PendingWork run.tid last.after status →
      ∀ e : Edge, e.before = {s with external := {s.external with tasks := T, time := τ}} →
        ChildSink.selected run.tid e = true →
        Engine.step P e.before e.decision = .next e.after e.events → PendingExitStep run last e status) :
    NextSource run past {s with external := {s.external with tasks := T, time := τ}} solo := by
  have notSys' (e) (cur : s.external.current = some run.tid) :
      (s.external.task? run.tid).map Task.phase ≠ some (.syscall e) := by
    cases found : s.external.task? run.tid with
    | none => simp
    | some t =>
      simp only [Option.map_some,ne_eq,Option.some.injEq]
      exact notSys t e cur found
  refine ⟨fun t found => src.live t (row.symm.trans found),
    fun t found active => editContext row notSys' (src.context t (row.symm.trans found) active),?_,
    fun t entry found => src.waits t entry (row.symm.trans found),
    fun t cause found => src.trap t cause (row.symm.trans found),
    fun t found active => src.input t (row.symm.trans found) active,
    fun t w found => src.exitWork t w (row.symm.trans found),paid,
    fun t found live => (src.sinkPair (row.symm.trans found) live).jointTables rfl rfl,
    fun t found live => (src.files t (row.symm.trans found) live).joint
      (.ofTables (congrArg (Option.map Task.fileTable) row) rfl rfl rfl)⟩
  intro pending
  obtain ⟨found,phase,selected⟩ := Contracts.Attempt.ref_task pending
  exact (notSys _ _ selected (row.symm.trans found) phase).elim

end ProvableZdr.Gate.Proof.Extra.EngineReplay
