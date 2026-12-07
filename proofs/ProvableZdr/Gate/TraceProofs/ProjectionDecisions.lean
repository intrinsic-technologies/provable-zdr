import ProvableZdr.Gate.TraceProofs.DecisionReplay
import ProvableZdr.Gate.TraceProofs.GeneratedSyscall
import ProvableZdr.Gate.TraceProofs.CompletedRuns
import ProvableZdr.Gate.TraceProofs.EntryEnvironment
import ProvableZdr.Gate.TraceProofs.DescriptorAliases
import ProvableZdr.Gate.TraceProofs.TrackedFile
import ProvableZdr.Gate.TraceProofs.PrefixReplies
import LinuxUserProofs.VM.Timer

/-! Live child decisions with the exec-time descriptor and inode information. -/
namespace ProvableZdr.Gate.FrameProofs
open ProvableZdr.Spec ProvableZdr.Spec.Gate
open LinuxUser LinuxUser.Machine LinuxUserProofs LinuxUserProofs.Generated LinuxUserProofs.EngineProjection
open ProvableZdr.Gate.Proof

/-- Identify a real task and its descriptor table, even while another task runs. -/
def ChildFdRows (tid : Tid) (k : KernelData) : Prop :=
  ∃ t table, k.task? tid = some t ∧ k.fileTable? t.fileTable = some table ∧ EngineFdAliases table

theorem ChildFdRows.withPhase {tid k t} (old : ChildFdRows tid k)
    (found : k.task? tid = some t) (phase : Task.Phase) :
    ChildFdRows tid (k.setTask tid {t with phase}) := by
  obtain ⟨task,table,atTask,atTable,alias⟩ := old
  obtain rfl := Option.some.inj (atTask.symm.trans found)
  exact ⟨{task with phase},table,by simp only [task?_setTask,ite_true],atTable,alias⟩

theorem ChildFdRows.grown {tid k u trap fails} (old : ChildFdRows tid k)
    (grown : Attempt.growStack? k tid trap fails = some u) : ChildFdRows tid u := by
  obtain ⟨task,table,atTask,atTable,alias⟩ := old
  obtain ⟨_,_,t,start,count,perms,kind,found,_,rfl⟩ := growStack?_eq_some grown
  obtain rfl := Option.some.inj (found.symm.trans atTask)
  refine ⟨{t with phase := .user},table,?_,?_,alias⟩
  · simp only [task?_modifyTask,ite_true]
    have same : (StackGrowth.grow k t.space start count perms kind).task? tid = k.task? tid := by
      unfold StackGrowth.grow
      split <;> rfl
    rw [same, found]
    rfl
  · unfold StackGrowth.grow
    split <;> exact atTable

/-- Extra facts used by the next file open, close, read, seek or mmap. -/
structure LiveFiles (tid : Tid) (file : FileId) (j s : KernelData) : Prop where
  repair : RepairResources tid j s
  inode : TrackedFile tid file j s
  jointFds : ChildFdRows tid j
  soloFds : ChildFdRows tid s

/-! The syscall handlers work first with `RepairResources`, while the file-backed
relation also carries the inode and descriptor facts used by the next call.  Keep
the conversion in one place so every handler can state only the file fact it
actually preserves. -/

theorem ProfileEntry.withLiveFile {tid left right file j s} {reads : Flags}
    (entry : ProfileEntry tid left right reads (RepairResources tid) j s)
    (inode : TrackedFile tid file j.external s.external)
    (jointFds : ChildFdRows tid j.external) (soloFds : ChildFdRows tid s.external) :
    ProfileEntry tid left right reads (LiveFiles tid file) j s := by
  exact { entry with ext := { entry.ext with extra := ⟨entry.ext.extra, inode, jointFds, soloFds⟩ } }

/-- The kernel saves a syscall context or restores user mode. Both descriptor tables,
the checkpoint inode and the aliases of its pages survive this task-table update. -/
theorem liveFile_phase (tid : Tid) (file : FileId) (left right : PipeId) :
    PhaseFrame tid left right (LiveFiles tid file) := by
  intro j s jt st h jl sl p
  have repair : ChildExternal tid left right (RepairResources tid) j s := {h with extra := h.extra.repair}
  have effect := childExternal_setTask repair jl sl {jt with phase := p} {st with phase := p} rfl rfl rfl rfl rfl rfl rfl
  refine {effect with extra := ⟨effect.extra,⟨h.extra.inode.jointAllocated,h.extra.inode.soloAllocated,?_⟩,
    h.extra.jointFds.withPhase jl p,h.extra.soloFds.withPhase sl p⟩}
  intro t r a b size lp rp ht hr ar br jr sr
  simp only [task?_setTask,ite_true,Option.some.injEq] at ht hr
  subst t; subst r
  exact h.extra.inode.aliases jl sl ar br jr sr

/-- If the joint syscall successor lost the caller, the solo kernel fails the same
guard. The proof uses only the two current/phase lookups and the mapped joint space. -/
theorem RunView.caller_back {tid left right j s} (rel : RunView tid left right j s)
    (ref : KernelData.UserExecution s.external tid) :
    ∃ caller, j.external.userExecution? tid = some caller := by
  obtain ⟨a,_,_,mapped,_,_⟩ := rel.pages
  have selected := rel.current.trans ref.selected
  have user : (j.external.task? tid).map Task.phase = some .user := rel.phase.trans (by
    rw [TaskAt.lookup ref.toTaskAt]
    have h := ref.user
    cases phase : ref.toTaskAt.task.phase <;> simp_all [Task.Phase.isUser])
  cases found : j.external.task? tid with
  | none => simp [found] at user
  | some task =>
    have phase : task.phase = .user := by simpa [found] using user
    have access : j.external.space? task.space = some a := by
      simpa only [KernelData.currentSpace?,KernelData.currentTask?,selected,Option.bind_some,found] using mapped
    obtain ⟨caller,h,_⟩ := userExecution?_of selected found phase (by simp [access])
    exact ⟨caller,h⟩

/-- At a nontrapping user instruction every possible kernel stop is ruled out.
For the syscall-successor guard, recover the joint caller from a solo one, so an
absent joint caller forces the same gap on the safe solo prefix. -/
theorem paired_run_no_stop {tid left right j s loaded ports history} {i : StepInputs}
    {jr : KernelData.UserExecution j.external tid} {sr : KernelData.UserExecution s.external tid}
    (jl : j.external.userExecution? tid = some jr) (sl : s.external.userExecution? tid = some sr)
    (paired : AttemptPair (RunView tid left right) (Attempt.run P j jr i) (Attempt.run P s sr i))
    (ordinary : ∀ trap after, Attempt.run P j jr i ≠ .trap trap after)
    (safe : Llama2c.PrefixSafe loaded tid ports) (before : AdmittedEdges loaded history s)
    (live : ∀ e ∈ history, Ladder.exitStatus? e.events = none) :
    (∀ g, Engine.step P j (.run i) ≠ .gap g) ∧ ∀ why, Engine.step P j (.run i) ≠ .brokenInvariant why := by
  have gap := (no_stop_after_prefix safe before live (.run i)).1
  simp only [Engine.step,jr.selected,sr.selected,Option.isNone_some,Bool.false_and,Bool.false_eq_true,ite_false,jl,sl] at gap ⊢
  generalize jruns : Attempt.run P j jr i = x at paired ⊢
  generalize sruns : Attempt.run P s sr i = y at paired gap
  cases paired with
  | reject => exact ⟨fun _ => nofun,fun _ => nofun⟩
  | completed => exact ⟨fun _ => nofun,fun _ => nofun⟩
  | gap g => exact (gap g rfl).elim
  | trap t _ => exact (ordinary t _ jruns).elim
  | @syscall after solo rel =>
    dsimp only at gap ⊢
    cases lost : after.external.userExecution? tid with
    | some ref => exact ⟨fun _ => nofun,fun _ => nofun⟩
    | none =>
      cases other : solo.external.userExecution? tid with
      | none => rw [other] at gap; exact (gap _ rfl).elim
      | some ref =>
        obtain ⟨_,found⟩ := rel.caller_back ref
        rw [lost] at found
        contradiction

end ProvableZdr.Gate.FrameProofs
