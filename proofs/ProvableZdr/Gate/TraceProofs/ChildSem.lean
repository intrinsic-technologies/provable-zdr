import ProvableZdr.Gate.TraceProofs.ProjectionDecisions
import ProvableZdr.Gate.TraceProofs.OpenAgree
import ProvableZdr.Gate.TraceProofs.ProjectionWalk
import ProvableZdr.Gate.TraceProofs.ParentControls
import ProvableZdr.Gate.TraceProofs.ProjectionRun

/-! # The child relation of the projection walk

`childSem` is the `sem` the decision walk carries between the joint machine (seen through
`engineSocketView`) and the standalone machine. It has one mode per place the engine can be
when a decision is taken:

* `user`: the engine is selected in user mode and the generated-step entry predicate holds,
  with the exec-time file facts `LiveFiles` (inode 7, the two descriptor tables);
* `syscall`: the engine has entered the kernel on both machines with the same saved entry,
  and the same `LiveFiles` relation holds on the post-entry states;
* `parked`: PID 1 runs. The engine was switched away from user mode at `before`, where the
  `user` mode held. The summary keeps what `preempted_profile_entry` reads from the interval:
  the parked observations (`parkedView`) and the host controls;
* `exited`: the joint engine is exiting or already reaped.

Every field reads the joint machine only through `v.machine` or the view's parked observations,
so `childSem` is a relation on `EngineSocketView`, as `WalkState` requires. -/
namespace ProvableZdr.Gate.FrameProofs
open ProvableZdr.Spec ProvableZdr.Spec.Gate

open LinuxUser LinuxUser.Machine LinuxUserProofs LinuxUserProofs.Generated LinuxUserProofs.EngineProjection
open LinuxUserProofs.TwoProcessFrame

/-- The engine's flags at a generated user instruction: compare the CPU at user privilege. -/
abbrev userReads : Flags := ⟨false,false,true⟩

inductive ChildMode (tid : Tid) (source left right : PipeId) (file : FileId)
    (v : EngineSocketView) (s : KernelState) : Prop where
  | user (entry : ProfileEntry tid left right userReads (LiveFiles tid file) v.machine s)
      (files : ∃ j, engineSocketView j = v ∧ OpenAgree tid j.external s.external)
  | syscall (saved : SyscallEntry)
      (joint : (v.machine.external.task? tid).map Task.phase = some (.syscall saved))
      (solo : (s.external.task? tid).map Task.phase = some (.syscall saved))
      (related : Rel (ChildExternal tid left right (LiveFiles tid file)) Flags.none v.machine s)
      (files : ∃ j, engineSocketView j = v ∧ OpenAgree tid j.external s.external)
  | parked {before parked : KernelState} {gate : Tid} {c : Child} {parent : Task}
      {gateContext template : ThreadContext} {outLog : List Event} {f : FileContents}
      (child : c.tid = tid) (different : gate ≠ tid) (owned : c.At before.external)
      (user : c.task.phase = .user)
      (away : UserSwitch before parked tid gate c.task parent gateContext outLog)
      (view : parkedView v c source left f = parkedView (engineSocketView parked) c source left f)
      (controls : HostControls template v.machine parked)
      (frame : GeneratedControlFrame template)
      (boot : HostControls template before (Machine.initialState P {}))
      (ring : s.CPL = 3) (valid : (LinuxUserProofs.Memory.space before.external).valid = true)
      (entry : ProfileEntry tid left right userReads (LiveFiles tid file) before s)
      (files : OpenAgree tid before.external s.external)
      (hostFacts : v.machine.external.hostFacts = before.external.hostFacts)
      (cursor : before.external.backing.nextPage ≤ v.machine.external.backing.nextPage)
  | exited (dying : ∀ t, v.machine.external.task? tid = some t → ∃ w, t.phase = .exiting w)

/-- The walk relation: `ChildMode` for the engine `tid`, its source and sink pipes on the
joint machine (`source`, `left`), the standalone sink (`right`) and the model inode `file`. -/
def childSem (tid : Tid) (source left right : PipeId) (file : FileId) : ChildRelation :=
  fun v s => ChildMode tid source left right file v s

/-! ## Reading the joint machine through the socket view

`withoutNetworkObjects` erases only sockets and open descriptions. None of the fields of the
generated-step relations or of `LiveFiles` reads them, so each relation holds on the erased
machine exactly when it holds on the machine. -/

theorem liveFiles_view_iff {tid left right file s} (k : KernelState) :
    ProfileEntry tid left right userReads (LiveFiles tid file) (engineSocketView k).machine s ↔
      ProfileEntry tid left right userReads (LiveFiles tid file) k s := by
  constructor <;> intro h <;>
    exact ⟨⟨h.view,⟨⟨⟨h.ext.extra.repair.minimum,h.ext.extra.repair.guardGap,h.ext.extra.repair.selected⟩,
      ⟨h.ext.extra.inode.jointAllocated,h.ext.extra.inode.soloAllocated,h.ext.extra.inode.aliases⟩,
      h.ext.extra.jointFds,h.ext.extra.soloFds⟩,h.ext.jointSelected,h.ext.soloSelected,h.ext.phase,
      h.ext.faultAddress,h.ext.sink,h.ext.pages⟩,h.nip,h.cr2,h.ce,h.user⟩,h.active⟩

theorem liveRel_view_iff {tid left right file s} (k : KernelState) :
    Rel (ChildExternal tid left right (LiveFiles tid file)) Flags.none (engineSocketView k).machine s ↔
      Rel (ChildExternal tid left right (LiveFiles tid file)) Flags.none k s := by
  constructor <;> intro h <;>
    exact ⟨h.view,⟨⟨⟨h.ext.extra.repair.minimum,h.ext.extra.repair.guardGap,h.ext.extra.repair.selected⟩,
      ⟨h.ext.extra.inode.jointAllocated,h.ext.extra.inode.soloAllocated,h.ext.extra.inode.aliases⟩,
      h.ext.extra.jointFds,h.ext.extra.soloFds⟩,h.ext.jointSelected,h.ext.soloSelected,h.ext.phase,
      h.ext.faultAddress,h.ext.sink,h.ext.pages⟩,h.nip,h.cr2,h.ce,h.user⟩

theorem task_view (k : KernelState) (tid : Tid) :
    (engineSocketView k).machine.external.task? tid = k.external.task? tid := rfl

theorem controls_view (template : ThreadContext) (k x : KernelState) :
    HostControls template (engineSocketView k).machine x ↔ HostControls template k x := Iff.rfl

/-! ## Constructors at actual joint states -/

theorem childSem_user {tid source left right file j s}
    (entry : ProfileEntry tid left right userReads (LiveFiles tid file) j s)
    (files : OpenAgree tid j.external s.external) :
    childSem tid source left right file (engineSocketView j) s :=
  .user ((liveFiles_view_iff j).mpr entry) ⟨j, rfl, files⟩

theorem childSem_syscall {tid source left right file j s saved}
    (joint : (j.external.task? tid).map Task.phase = some (.syscall saved))
    (solo : (s.external.task? tid).map Task.phase = some (.syscall saved))
    (related : Rel (ChildExternal tid left right (LiveFiles tid file)) Flags.none j s)
    (files : OpenAgree tid j.external s.external) :
    childSem tid source left right file (engineSocketView j) s :=
  .syscall saved joint solo ((liveRel_view_iff j).mpr related) ⟨j, rfl, files⟩

/-- The decision after a paired generated instruction, in either nontrapping outcome. -/
theorem childSem_of_runSuccess {tid source left right file j s}
    (success : RunSuccess tid left right (LiveOpen tid file) j s) :
    childSem tid source left right file (engineSocketView j) s := by
  cases success with
  | user entry =>
    exact childSem_user { entry with ext := { entry.ext with extra := entry.ext.extra.1 } } entry.ext.extra.2
  | syscall saved joint solo related =>
    exact childSem_syscall joint solo { related with ext := { related.ext with extra := related.ext.extra.1 } }
      related.ext.extra.2

/-! ## Eliminators at actual joint states -/

/-- In parked mode the joint engine task is the one `away` parked. -/
theorem ChildMode.parked_task {tid source left j}
    {before parked : KernelState} {gate : Tid} {c : Child} {parent : Task}
    {gateContext : ThreadContext} {outLog : List Event} {f : FileContents}
    (child : c.tid = tid) (away : UserSwitch before parked tid gate c.task parent gateContext outLog)
    (view : parkedView (engineSocketView j) c source left f = parkedView (engineSocketView parked) c source left f) :
    (j.external.task? tid).map Task.phase = some (.parked (ThreadContext.capture before)) := by
  have h : j.external.task? c.tid = parked.external.task? c.tid := congrArg (fun v => v.1.1) view
  rw [child, away.parked] at h
  rw [h]
  rfl

/-- The joint engine task is not exiting, so the exited mode is impossible. -/
theorem not_exited {tid : Tid} {k : KernelData} {p : Task.Phase}
    (dying : ∀ t, k.task? tid = some t → ∃ w, t.phase = .exiting w)
    (phase : (k.task? tid).map Task.phase = some p) (live : ∀ w, p ≠ .exiting w) : False := by
  cases found : k.task? tid with
  | none => rw [found] at phase; cases phase
  | some t =>
    obtain ⟨w,exiting⟩ := dying t found
    rw [found] at phase
    simp only [Option.map_some, Option.some.injEq] at phase
    exact live w (phase ▸ exiting)

/-- In user mode the next selected decision reads the actual joint machine. -/
theorem ChildMode.user_entry {tid source left right file j s}
    (mode : childSem tid source left right file (engineSocketView j) s)
    (active : (j.external.task? tid).map Task.phase = some .user) :
    ProfileEntry tid left right userReads (LiveOpen tid file) j s := by
  cases mode with
  | user entry files =>
    obtain ⟨j', eq, agree⟩ := files
    have live := (liveFiles_view_iff j).mp entry
    exact { live with ext := { live.ext with extra := ⟨live.ext.extra, OpenAgree.view (j := j) eq agree⟩ } }
  | syscall saved joint _ _ _ =>
    rw [task_view, active] at joint
    cases joint
  | parked child _ _ _ away view _ _ _ _ _ _ _ _ _ =>
    rw [ChildMode.parked_task child away view] at active
    cases active
  | exited dying => exact (not_exited dying active (fun _ => nofun)).elim

/-- At a reply to the engine's pending call, the related post-entry states. -/
theorem ChildMode.syscall_rel {tid source left right file j s saved}
    (mode : childSem tid source left right file (engineSocketView j) s)
    (pending : (j.external.task? tid).map Task.phase = some (.syscall saved)) :
    (s.external.task? tid).map Task.phase = some (.syscall saved) ∧
      Rel (ChildExternal tid left right (LiveFiles tid file)) Flags.none j s ∧
      OpenAgree tid j.external s.external := by
  cases mode with
  | user entry _ =>
    have active := entry.active
    rw [task_view, pending] at active
    cases active
  | syscall saved' joint solo related files =>
    rw [task_view, pending] at joint
    cases joint
    obtain ⟨j', eq, agree⟩ := files
    exact ⟨solo,(liveRel_view_iff j).mp related,agree.view eq⟩
  | parked child _ _ _ away view _ _ _ _ _ _ _ _ _ =>
    rw [ChildMode.parked_task child away view] at pending
    cases pending
  | exited dying => exact (not_exited dying pending (fun _ => nofun)).elim

/-! ## The parked mode across PID 1's turns -/

end ProvableZdr.Gate.FrameProofs
