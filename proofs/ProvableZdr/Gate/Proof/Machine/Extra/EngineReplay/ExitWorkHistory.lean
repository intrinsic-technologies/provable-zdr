import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.ParentKillLate
import ProvableZdr.Gate.LinuxLemmas.ExternalPipe

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserProofs

/-- The last retained child edge in an open, uncut attempt is followed only by
physical edges skipped by that child's projection. -/
theorem Recorded.lastSelectedSuffix {h s w i q run joint last}
    (inv : Invariant installed h s w) (rec : Recorded h i q run joint)
    (cur : Current h i q run.tid) (atLast : run.steps.getLast? = some last) :
    ∃ pre tail, h = (pre ++ [last]) ++ tail ∧ ∀ x ∈ tail, ChildSink.selected run.tid x = false := by
  obtain ⟨child,input,output⟩ := rec.channels
  have quiet := fun k hk => Launch.send82Quiet_of_invariant inv k (Nat.le_of_lt hk)
  have open_ := (Launch.strictWindowInv_monAt installed h quiet).win.open_iff i q rec.attempt
  have window : h.take (q.beginAt + 1) ++ attemptEdges (history h) q = h := by
    simp only [attemptEdges,open_.mpr cur.1,Option.getD_none]
    rw [List.take_of_length_le (l := h) (i := h.length + 1) (by omega)]
    exact List.take_append_drop _ _
  have proj := rec.projection
  unfold childProjection at proj
  simp only [child,input,output,Option.bind_eq_bind,Option.bind_some,cur.2.2,Option.getD_none] at proj
  have split := (List.takeWhile_append_dropWhile (p := fun x => !executed x run.tid)
    (l := attemptEdges (history h) q))
  cases rest : (attemptEdges (history h) q).dropWhile (fun x => !executed x run.tid) with
  | nil => simp [rest,guard] at proj; contradiction
  | cons start after =>
    rw [rest] at split proj
    simp only [Option.pure_def,Option.some.injEq] at proj
    have steps := congrArg ChildRun.steps proj
    change after.filter (ChildSink.selected run.tid) = run.steps at steps
    rw [← steps,List.getLast?_filter] at atLast
    obtain ⟨_,suffix,front,rev,skip⟩ := List.find?_eq_some_iff_append.mp atLast
    have eq := congrArg List.reverse rev
    simp only [List.reverse_reverse,List.reverse_append,List.reverse_cons] at eq
    refine ⟨h.take (q.beginAt+1) ++ (attemptEdges (history h) q).takeWhile (fun x => !executed x run.tid)
      ++ [start] ++ front.reverse, suffix.reverse, ?_, ?_⟩
    · apply window.symm.trans
      have span := congrArg (fun xs => h.take (q.beginAt + 1) ++ xs) split.symm
      apply span.trans
      rw [eq]
      simp
    · intro x member
      simpa using skip x (by simpa using member)

/-- The exit code of the work owned by a task, including the absence of staged work. -/
def workCode (tid : Tid) (s : KernelState) : Option ExitStatus :=
  (s.external.task? tid).bind fun t => t.exitWork.map Task.ExitWork.status

private theorem code_of_phase {s u tid}
    (same : (u.external.task? tid).map Task.phase = (s.external.task? tid).map Task.phase) :
    workCode tid u = workCode tid s := by
  cases next : u.external.task? tid <;> cases old : s.external.task? tid <;>
    simp [next,old] at same <;> simp [workCode,Task.exitWork, *]

theorem parentKillWorkCode {h s w answers u es c tid} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (step : Engine.step P s (.reply answers) = .next u es)
    (call : (Edge.mk s (.reply answers) u es).call = some c) (parent : c.tid = pid1)
    (nr : c.nr = 62) (other : tid ≠ pid1) : workCode tid u = workCode tid s :=
  code_of_phase ((parentKillFrame inv src step call parent nr).phases tid other)

/-- A PID-1 instruction and its page-fault retries keep the child's exit work. A
syscall entry edits only PID 1, and a fatal user trap of namespace init cannot be accepted. -/
theorem parentRunWorkCode {s u inputs es tid} (mi : MachineInv s) (other : tid ≠ pid1)
    (current : s.external.current = some pid1) (step : Engine.step P s (.run inputs) = .next u es) :
    workCode tid u = workCode tid s := by
  simp only [Engine.step,current,Option.isNone_some,Bool.false_and,Bool.false_eq_true,ite_false] at step
  cases user : s.external.userExecution? pid1 with
  | none => simp [user] at step
  | some task =>
    simp only [user] at step
    have preserves {mid} (ran : Attempt.run P s task inputs = .completed mid ∨
        Attempt.run P s task inputs = .syscall mid ∨ ∃ trap, Attempt.run P s task inputs = .trap trap mid) :
        workCode tid mid = workCode tid s := by
      have views := (attempt_signalFrame generatedPlatformFrame.signalFrame tid inputs task ran).symm
      have eq := congrArg (fun obs => obs.bind fun v => v.2.1.map Task.ExitWork.status) views
      simpa only [workCode,Option.bind_map,Function.comp_def,taskSignalView] using eq
    cases ran : Attempt.run P s task inputs <;> simp only [ran] at step
    case reject => contradiction
    case gap => contradiction
    case completed => cases step; exact preserves (.inl ran)
    case syscall mid =>
      cases atMid : mid.external.userExecution? pid1 with
      | none => rw [atMid] at step; contradiction
      | some caller =>
        rw [atMid] at step
        cases step
        apply Eq.trans _ (preserves (.inr (.inl ran)))
        change ((_root_.LinuxUser.KernelData.setTask mid.external pid1 _).task? tid).bind _ = _
        rw [task?_setTask,ite_eq_right (Ne.symm other)]
        rfl
    case trap trap mid =>
      cases atMid : mid.external.taskAt? pid1 with
      | none => rw [atMid] at step; contradiction
      | some ref =>
        rw [atMid] at step
        obtain ⟨_,_,_,ordinary,_⟩ := accepted_trap_groupExit mi task ran ref step
        have same := (Files.attempt_processes generatedPlatformFrame inputs task (.inr (.inr ⟨trap,ran⟩))).2.2 pid1
        obtain ⟨init,initial,root,_⟩ := mi.pid1.pid1Process.task
        rw [show mid.external.task? pid1 = some ref.task from Option.get_mem ref.present,initial] at same
        exact (ordinary ((Option.some.inj same).trans root)).elim

/-- An external reap may change a wait of a blocked task, but preserves its exit work. -/
private theorem reapCode {s u pid es} (tid : Tid)
    (step : Engine.step P s (.reapExternal pid) = .next u es) : workCode tid u = workCode tid s := by
  simp only [Engine.step] at step
  split at step <;> try contradiction
  split at step <;> try contradiction
  rename_i next got
  cases step
  unfold KernelData.reapExternal at got
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at got
  obtain ⟨_,_,_,_,rfl⟩ := got
  have same := congrArg (fun obs => obs.bind fun v => v.2.1.map Task.ExitWork.status)
    (reap_task_signalView s.external pid tid)
  simpa only [workCode,Option.bind_map,Function.comp_def,taskSignalView] using same

theorem actorlessWorkCode {s d u es} (tid : Tid) (mi : MachineInv s) (act : actor s d = none)
    (step : Engine.step P s d = .next u es) : workCode tid u = workCode tid s := by
  cases d with
  | schedule _ | resume _ _ => contradiction
  | externalPipeEnd _ => external_pipe_end
  | reapExternal pid => exact reapCode tid step
  | network id event =>
    obtain ⟨tasks,_⟩ := network_child_tables step
    simp only [workCode, KernelData.task?,tasks]
  | trigger file answers =>
    rcases VM.engine_trigger_every P s file answers with reject | ⟨_,_,_,_,_,_,_,expired,_⟩
    · rw [reject] at step; contradiction
    · rw [expired] at step; cases step; rfl
  | run _ | reply _ =>
    obtain ⟨_,procs⟩ := mi.procs
    have idle : s.external.current = none := act
    simp [Engine.step,idle,procs.noNotification] at step

end ProvableZdr.Gate.Proof.Extra.EngineReplay
