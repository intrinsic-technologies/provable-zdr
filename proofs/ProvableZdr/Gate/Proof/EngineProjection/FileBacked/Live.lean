import ProvableZdr.Gate.Proof.EngineProjection.FileBacked.Run

namespace ProvableZdr.Gate.Proof.EngineProjectionCases.FileBacked
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserProofs Extra.EngineReplay

/-- Exit cleanup can release the task's memory. A later pending call requires
a task outside exit work, where the allocation invariant still applies. -/
def LiveLayout (tid : Tid) (k : KernelData) : Prop :=
  ∀ t, k.task? tid = some t → (∀ w, t.phase ≠ .exiting w) → KernelLayout k

theorem KernelLayout.live {k tid} (h : KernelLayout k) : LiveLayout tid k := fun _ _ _ => h

theorem LiveLayout.tables {tid k u} (h : LiveLayout tid k) (tasks : u.tasks = k.tasks)
    (spaces : memoryTables u = memoryTables k) : LiveLayout tid u := by
  intro t row active
  exact (h t (by simpa only [KernelData.task?,tasks] using row) active).of_spaces spaces

theorem LiveLayout.network {tid s u id event log} (h : LiveLayout tid s.external)
    (step : Engine.step P s (.network id event) = .next u log) : LiveLayout tid u.external :=
  h.tables (congrArg (fun v : EngineProjection.EngineSocketView => v.machine.external.tasks) (EngineProjection.network_view step))
    (congrArg (fun v : EngineProjection.EngineSocketView => memoryTables v.machine.external) (EngineProjection.network_view step))

theorem LiveLayout.trigger {tid s u id ans log} (h : LiveLayout tid s.external)
    (step : Engine.step P s (.trigger id ans) = .next u log) : LiveLayout tid u.external := by
  rcases VM.engine_trigger_every P s id ans with rejected | ⟨_,_,_,_,_,_,_,accepted,_⟩
  · rw [step] at rejected; contradiction
  · obtain ⟨rfl,_⟩ := Step.Result.next.inj (step.symm.trans accepted)
    exact h

theorem LiveLayout.reap {tid s u pid log} (h : LiveLayout tid s.external)
    (step : Engine.step P s (.reapExternal pid) = .next u log) : LiveLayout tid u.external := by
  simp only [Engine.step] at step
  split at step <;> try contradiction
  split at step <;> try contradiction
  rename_i _ reaped
  cases step
  unfold KernelData.reapExternal at reaped
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at reaped
  obtain ⟨_,_,_,_,rfl⟩ := reaped
  intro t row active
  change (s.external.reapProcess pid).tasks[tid]? = some t at row
  simp only [KernelData.reapProcess,Std.TreeMap.getElem?_map] at row
  obtain ⟨before,found,rfl⟩ := Option.map_eq_some_iff.mp row
  apply h before found
  intro w exiting
  apply active w
  simp [exiting]

theorem LiveLayout.run {tid s u i es} (h : LiveLayout tid s.external) (owners : SoloOwners tid s.external)
    (step : Engine.step P s (.run i) = .next u es) (edits : KernelFrame.RunEdits s.external u.external) :
    LiveLayout tid u.external := by
  obtain ⟨id,t,_,row,user,_⟩ := VM.engine_run_user step
  obtain rfl := (owners.owner _ _ row).1
  exact ((h t row (by simp [user])).run edits).live

theorem stageLive {loaded tid ports past s u es ans t work r}
    (safe : Llama2c.PrefixSafe loaded tid ports) (history : AdmittedEdges loaded past s)
    (live : ∀ e ∈ past, Ladder.exitStatus? e.events = none)
    (old : SoloOwners tid s.external) (modes : SoloModes s.external)
    (clean : NoHiddenCompletions s) (cur : s.external.current = some tid)
    (row : s.external.task? tid = some t) (phase : t.phase = .exiting work)
    (early : work.stage = .cleanup ∨ work.stage = .release)
    (ran : Syscalls.runOutcome s.external ans (Syscalls.advanceExit work) (Engine.cpuInfo P) = .ok r)
    (done_ : Engine.completeSyscall P s tid r = .next u es) : LiveLayout tid u.external := by
  have changed : r.outcome = .exits ∧ SoloStageUpdate s.external r.kernel tid work := by
    rcases early with cleanup | release
    · exact soloCleanup cur row (fun id t e w f b => ((clean id t f).2.1 e w b).elim) cleanup ran
    · have noWait : work.wait = none := by simpa only [phase,SoloMode] using modes tid t row
      obtain ⟨out,next⟩ := soloRelease cur row (old.singleton row) phase release noWait
        (soloTerminalFiles safe history live row) ran
      exact ⟨out,s.external,{work with stage := .notify},rfl,rfl,rfl,next⟩
  rw [(completeSyscall_exits changed.1 done_).1]
  obtain ⟨v,w,_,_,_,eq⟩ := changed.2
  rw [eq]
  intro a found active
  change (v.modifyTask tid _).task? tid = some a at found
  rw [task?_modifyTask,ite_eq_left rfl] at found
  obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp found
  exact (active w rfl).elim

theorem pendingOfLive {run past s solo} (source : NextSource run past s solo)
    (call : KernelData.PendingSyscall s.external run.tid) (live : LiveLayout run.tid solo.external) :
    Backed (LinuxUserProofs.Memory.space s.external) := by
  obtain ⟨_,found,phase⟩ := pendingSyscall_lookup call
  have mode := source.context call.task found (.inr (.inr ⟨_,phase⟩))
  obtain ⟨atTask,_,_⟩ := ChildMode.syscall_rel (saved := call.entry) mode (by simp [found,phase])
  obtain ⟨t,row,syscall⟩ := Option.map_eq_some_iff.mp atTask
  exact atPending source call ((live _ row (by simp [syscall])).task _)

end ProvableZdr.Gate.Proof.EngineProjectionCases.FileBacked
