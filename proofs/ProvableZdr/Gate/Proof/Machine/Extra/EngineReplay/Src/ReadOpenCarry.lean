import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.OpenSlotSteps
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Run
import LinuxUserProofs.Step.Growth.Kill

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserProofs LinuxUserProofs.EngineProjection

private def childTable (k : KernelData) (tid : Tid) : Option FileTable :=
  (k.task? tid).bind fun t => k.fileTable? t.fileTable

/-- The relational observations that must stay with this particular solo witness
through instruction and network edges. -/
def ReadOpenCarry (run : ChildRun) (j s : KernelState) : Prop :=
  StdinReadLayout run j s ∧ ∀ a b, childTable j.external run.tid = some a →
    childTable s.external run.tid = some b → OpenSlotBits a b

/-- The fields observed by instruction steps up to the next pending reply. -/
private def rows (tid : Tid) (k u : KernelData) : Prop :=
  childTable u tid = childTable k tid ∧ u.pipes = k.pipes

private theorem setPhase (k : KernelData) (t id : Tid) (task : Task) (phase : Task.Phase) (found : k.task? id = some task) :
    rows t k (k.setTask id {task with phase}) := by
  refine ⟨?_,rfl⟩
  by_cases same : id = t
  · subst t; simp only [childTable,task?_setTask,ite_true,found,Option.bind_some]; rfl
  · simp only [childTable,task?_setTask,ite_eq_right same]; rfl

private theorem modifiedRows (k : KernelData) (t id : Tid) (f : Task → Task) (same : ∀ x, (f x).fileTable = x.fileTable) :
    rows t k (k.modifyTask id f) := by
  refine ⟨?_,rfl⟩
  simp only [childTable,task?_modifyTask]
  by_cases atId : id = t
  · subst t
    simp only [ite_true]
    cases slot : k.task? id with
    | none => rfl
    | some x =>
      change k.fileTable? (f x).fileTable = k.fileTable? x.fileTable
      rw [same]
  · rw [ite_eq_right atId]
    rfl

private theorem runRows {s u : KernelState} {i es} (t : Tid)
    (pass : es = [] ∨ ∃ tid, ∃ ref : KernelData.UserExecution s.external tid,
      s.external.userExecution? tid = some ref ∧ ∃ mid, Attempt.run P s ref i = .completed mid ∨ Attempt.run P s ref i = .syscall mid)
    (step : Engine.step P s (.run i) = .next u es) : rows t s.external u.external := by
  have trans {k u v} (a : rows t k u) (b : rows t u v) : rows t k v := ⟨b.1.trans a.1,b.2.trans a.2⟩
  have attempt := @Files.attempt_relation (rows t) trans (by
    intro s u stamp fault raw
    obtain ⟨b,change⟩ := (generatedPlatformFrame s u stamp fault raw).changes
    rcases change with eq | ⟨id,task,trap,_,found,_,eq⟩
    · rw [eq]; exact ⟨rfl,rfl⟩
    · rw [eq]; exact setPhase {s.external with backing := b} t id task (.trapped trap) found) (by
      intro k u tid trap repair
      unfold Attempt.repairWrite? at repair
      simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at repair
      obtain ⟨_,_,_,_,_,_,_,_,_,copy,rfl⟩ := repair
      unfold KernelData.copyFilePage at copy
      simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at copy
      obtain ⟨_,_,⟨_,_⟩,_,rfl⟩ := copy
      exact trans (show rows t k _ from ⟨rfl,rfl⟩) (modifiedRows _ _ _ _ (fun _ => rfl))) (by
      intro k u id trap fail growth
      obtain ⟨_,_,_,_,_,_,_,_,_,rfl⟩ := growStack?_eq_some growth
      unfold StackGrowth.grow
      split <;> exact trans (show rows t k _ from ⟨rfl,rfl⟩) (modifiedRows _ _ _ _ (fun _ => rfl)))
  rcases Files.run_relation_or_trapped (rows t) (fun i user ran => attempt i user ran)
    (fun caller entry h => trans h (setPhase _ _ _ _ _ (TaskAt.lookup caller.toTaskAt))) step with
      held | ⟨actor,task,after,trap,ref,cur,row,ran,trapped⟩
  · exact held
  · rcases pass with rfl | ⟨id,user,found,pass⟩
    · exact (trapped_ne_next_nil P after ref trap i.failingFrameGrowths u trapped.2.2).elim
    obtain rfl := Option.some.inj (user.selected.symm.trans cur)
    cases Option.some.inj (found.symm.trans row)
    obtain ⟨_,ok | ok⟩ := pass <;> rw [ok] at ran <;> contradiction

private theorem moveCarry {run j s u v} (old : ReadOpenCarry run j s)
    (joint : rows run.tid j.external u.external) (solo : rows run.tid s.external v.external) :
    ReadOpenCarry run u v := by
  obtain ⟨⟨p,q,jp,sq,layout,one⟩,«slots»⟩ := old
  exact ⟨⟨p,q,by simpa only [KernelData.pipe?,joint.2] using jp,
    by simpa only [KernelData.pipe?,solo.2] using sq,layout,one⟩,
    fun a b ja sb => «slots» _ _ (joint.1 ▸ ja) (solo.1 ▸ sb)⟩

/-- Both sides of an eventless matched run preserve the source rows. Syscall entry
is eventless; a delivered trap always produces at least the trap event. -/
theorem carryAfterEventlessRuns {run j s u v i} (old : ReadOpenCarry run j s)
    (js : Engine.step P j (.run i) = .next u []) (ss : Engine.step P s (.run i) = .next v []) :
    ReadOpenCarry run u v := moveCarry old (runRows _ (.inl rfl) js) (runRows _ (.inl rfl) ss)

theorem carryAfterNetwork {run j s u id event es} (old : ReadOpenCarry run j s)
    (step : Engine.step P j (.network id event) = .next u es) : ReadOpenCarry run u s := by
  obtain ⟨tasks,_,_,_,tables,_⟩ := network_child_tables step
  have taskEq : u.external.task? = j.external.task? := funext fun _ => by simp only [KernelData.task?,tasks]
  apply moveCarry old _ ⟨rfl,rfl⟩
  exact ⟨by simp only [childTable,taskEq,KernelData.fileTable?,tables],
    congrArg (fun view : EngineSocketView => view.machine.external.pipes) (network_view step)⟩

theorem liveSiteExtraOfCarry {run loaded j s jt st e} (site : ChildSyscallSiteSrc run loaded j s jt st e)
    (carry : ReadOpenCarry run j s) : LiveSiteExtra run loaded j s := by
  refine liveSiteExtraOfLayoutSlots site carry.1 ?_
  intro a b ta tb ja sb ha hb n bound
  exact (carry.2 ta tb (by simpa only [childTable,ja,Option.bind_some] using ha)
    (by simpa only [childTable,sb,Option.bind_some] using hb)).occupied bound

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
