import ProvableZdr.Gate.LinuxLemmas.Mmap
import ProvableZdr.Gate.TraceProofs.ChildSem
import ProvableZdr.Gate.TraceProofs.ParkedReturn

/-! # The switch back to the parked engine

`childSem_switch_back`: when PID 1 schedules the parked engine, the joint engine resumes in
`childSem`'s user mode. The generated-step entry comes from `preempted_profile_entry_of`; the
`LiveFiles` extras across the interval come from the parked observations, the parked mode's host
facts and cursor, and `repairGrow`, whose shape is genpair's `RepairResources.grow`
(`LinuxUserProofs.KernelGrowth`): integration binds it with
`fun h hf c t sp l => RepairResources.grow h ⟨hf, c⟩ t sp l`. -/
namespace ProvableZdr.Gate.FrameProofs
open ProvableZdr.Spec ProvableZdr.Spec.Gate

open LinuxUser LinuxUser.Machine LinuxUserProofs LinuxUserProofs.Generated
open LinuxUserProofs.TwoProcessFrame LinuxUserProofs.EngineProjection

/-- The shape of genpair's `RepairResources.grow`, with `KernelGrows` spelled as its two fields. -/
def RepairGrow (tid : Tid) : Prop :=
  ∀ {j j' s : KernelData}, RepairResources tid j s → j'.hostFacts = j.hostFacts →
    j.backing.nextPage ≤ j'.backing.nextPage → j'.task? tid = j.task? tid →
    (∀ jt, j.task? tid = some jt → j'.space? jt.space = j.space? jt.space) →
    (∀ jt, j.task? tid = some jt → j'.limits? jt = j.limits? jt) → RepairResources tid j' s

/-- Restoring a parked child keeps its retry limits, host settings and
address space. Growing the joint allocator preserves every old PTE bound. -/
theorem repairGrow_of_tables (tid : Tid) : RepairGrow tid := by
  intro j next solo old host cursor tasks spaces limits
  refine ⟨?_,?_,?_⟩
  · exact (ProvableZdr.Gate.LinuxLemmas.mmapMinAddrAtLeast_of_hostFacts host).trans old.minimum
  · simpa only [KernelData.stackGuardGap,host] using old.guardGap
  intro jt st a b atJoint atSolo mapped stand
  have was := tasks ▸ atJoint
  obtain ⟨readOnly,allocated,soloAllocated,sameLimits⟩ :=
    old.selected jt st a b was atSolo ((spaces jt was).symm.trans mapped) stand
  exact ⟨readOnly,fun v p id page backed => Nat.lt_of_lt_of_le (allocated v p id page backed) cursor,
    soloAllocated,(congrArg (fun x : Option ResourceLimits => x.getD {}) (limits jt was)).trans sameLimits⟩

theorem childSem_of_restore {tid : Tid} {source left right : PipeId} {j resumed s : KernelState}
    {nextChild : Task} {ctx : ThreadContext} {inLog : List Event}
    (mode : childSem tid source left right 7 (engineSocketView j) s)
    (found : j.external.task? tid = some nextChild) (waiting : nextChild.phase = .parked ctx)
    (back : ParkedRestore j resumed tid nextChild ctx inLog)
    (repairGrow : RepairGrow tid) :
    childSem tid source left right 7 (engineSocketView resumed) s := by
  have phase : (j.external.task? tid).map Task.phase = some (.parked ctx) := by rw [found, Option.map_some, waiting]
  cases mode with
  | user entry _ =>
    have active := entry.active
    rw [task_view, phase] at active
    cases active
  | syscall _ joint _ _ _ =>
    rw [task_view, phase] at joint
    cases joint
  | exited dying => exact (not_exited dying phase (fun _ => nofun)).elim
  | @parked before parked gate' c parent gateContext template outLog f child different owned user away view
      controls frame boot ring valid entry files hostFacts cursor =>
    subst child
    -- The observations at the resumed state equal those at the switch away.
    have resumedTables := back.tables
    have parkedTables := away.tables
    have activeBefore : before.external.task? c.tid = some c.task := owned.2.1
    have taskEq : j.external.task? c.tid = parked.external.task? c.tid := congrArg (fun v => v.1.1) view
    have saved : nextChild = {c.task with phase := .parked (ThreadContext.capture before)} :=
      Option.some.inj (found.symm.trans (taskEq.trans away.parked))
    have resumedTask : resumed.external.task? c.tid = before.external.task? c.tid := by
      rw [back.active, activeBefore, saved]
      conv => lhs; rw [← user]
    have view' {α : Type} (g : KernelData → α)
        (hj : g resumed.external = g j.external) (hp : g parked.external = g before.external)
        (hv : g j.external = g parked.external) : g resumed.external = g before.external :=
      hj.trans (hv.trans hp)
    have spaceEq : resumed.external.space? c.task.space = before.external.space? c.task.space :=
      view' (·.space? c.task.space) (by rw [resumedTables] <;> rfl) (by rw [parkedTables] <;> rfl)
        (congrArg (fun v => v.1.2.2.1) view)
    have processEq : resumed.external.process? c.task.process = before.external.process? c.task.process :=
      view' (·.process? c.task.process) (by rw [resumedTables] <;> rfl) (by rw [parkedTables] <;> rfl)
        (congrArg (fun v => v.1.2.1) view)
    have tableEq : resumed.external.fileTable? c.task.fileTable = before.external.fileTable? c.task.fileTable :=
      view' (·.fileTable? c.task.fileTable) (by rw [resumedTables] <;> rfl) (by rw [parkedTables] <;> rfl)
        (congrArg (fun v => v.1.2.2.2.1) view)
    have fsEq : resumed.external.fileSystem = before.external.fileSystem :=
      view' (·.fileSystem) (by rw [resumedTables] <;> rfl) (by rw [parkedTables] <;> rfl)
        (congrArg (fun v => v.1.2.2.2.2.2.1) view)
    have fileEq : ∀ id, (resumed.external.openFiles.openFiles.get? id).map (fun f => (f.offset, f.status)) =
        (before.external.openFiles.openFiles.get? id).map (fun f => (f.offset, f.status)) := by
      intro id
      have hv : (engineSocketView j).file = (engineSocketView parked).file := congrArg (fun v => v.1.2.2.2.2.2.2.1) view
      have hj : resumed.external.openFiles = j.external.openFiles := by rw [resumedTables]
      have hp : parked.external.openFiles = before.external.openFiles := by rw [parkedTables]
      calc _ = (j.external.openFiles.openFiles.get? id).map (fun f => (f.offset, f.status)) := by rw [hj]
        _ = ((engineSocketView j).file id).map (fun f => (f.offset, f.status)) := (view_file_fields j id).symm
        _ = ((engineSocketView parked).file id).map (fun f => (f.offset, f.status)) := by rw [hv]
        _ = (parked.external.openFiles.openFiles.get? id).map (fun f => (f.offset, f.status)) := view_file_fields parked id
        _ = _ := by rw [hp]
    have hostEq : resumed.external.hostFacts = before.external.hostFacts := by
      rw [resumedTables]; exact hostFacts
    have cursorLe : before.external.backing.nextPage ≤ resumed.external.backing.nextPage := by
      rw [resumedTables]; exact cursor
    -- The `LiveFiles` extras at the resumed state.
    have extra (_ : parkedView (engineSocketView resumed) c source left f =
        parkedView (engineSocketView before) c source left f)
        (old : LiveFiles c.tid 7 before.external s.external) : LiveFiles c.tid 7 resumed.external s.external := by
      refine ⟨repairGrow old.repair hostEq cursorLe resumedTask ?_ ?_, ⟨?_, old.inode.soloAllocated, ?_⟩, ?_, old.soloFds⟩
      · intro jt jt'
        rw [activeBefore] at jt'
        cases jt'
        exact spaceEq
      · intro jt jt'
        rw [activeBefore] at jt'
        cases jt'
        simp only [KernelData.limits?, processEq]
      · exact InodeAllocated.transport old.inode.jointAllocated (by rw [fsEq]) cursorLe
      · intro jt st a b size lp rp ja sb aa bb jl sl
        rw [resumedTask] at ja
        rw [activeBefore] at ja
        cases ja
        rw [spaceEq] at aa
        rw [fsEq] at jl
        exact old.inode.aliases activeBefore sb aa bb jl sl
      · obtain ⟨t, table, atTask, atTable, alias⟩ := old.jointFds
        rw [activeBefore] at atTask
        cases atTask
        exact ⟨c.task, table, resumedTask.trans activeBefore, tableEq.trans atTable, alias⟩
    have resumedEntry := preempted_profile_entry_of_restore (resumed := resumed) source left right (facts := LiveFiles c.tid 7)
      (reads := userReads) different owned user away view controls found waiting back boot ring valid entry extra
      nofun nofun
    refine childSem_user resumedEntry ⟨?_⟩
    intro jt st jtab stab fd se sf hj hs htab hstab hse hsf
    rw [resumedTask, activeBefore] at hj
    cases hj
    rw [tableEq] at htab
    obtain ⟨je,jf,slot,hjf,off,flags⟩ := files.fromSolo activeBefore hs htab hstab hse hsf
    have fields := fileEq je.openFileId
    rw [hjf] at fields
    cases hb : resumed.external.openFiles.openFiles.get? je.openFileId with
    | none => rw [hb] at fields; cases fields
    | some g =>
      rw [hb] at fields
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at fields
      exact ⟨je,g,slot,hb,fields.1.trans off,fields.2.trans flags⟩

end ProvableZdr.Gate.FrameProofs
