import ProvableZdr.Gate.TraceProofs.TerminalExit
import LinuxUserProofs.Process.ExitReplay
import LinuxUserProofs.VM.Reply

/-! Match a selected child's cleanup stages after the solo child has emitted its exit. -/
namespace ProvableZdr.Gate.FrameProofs
open ProvableZdr.Spec ProvableZdr.Spec.Gate

open LinuxUser LinuxUser.Syscalls LinuxUserProofs LinuxUserProofs.EngineProjection

/-- Both cleanup substages of a single-threaded child use the empty packet when
its robust list is empty and no other task shares its memory. A peer may have rseq
registered, since the cleanup leaves all address spaces and backing unchanged. -/
theorem cleanup_packet {p : Machine.Platform} {s : KernelState} {tid : Tid} {t work}
    (current : s.external.current = some tid) (found : s.external.task? tid = some t)
    (phase : t.phase = .exiting work) (stage : work.stage = .cleanup) (started : work.childTidStore = none)
    (robust : t.robustHead = 0) (privateSpace : Exit.mmShared s.external tid t = false)
    (answers : List Answer) :
    Engine.step p s (.reply answers) =
      if answers = [] then .next {s with external := afterCleanup s.external tid t work} [] else .reject := by
  have body := cleanup_body s.external tid t work current found stage started robust privateSpace answers (Engine.cpuInfo p)
  have wrapped := VM.growingStacks_run_ok _ ⟨s.external, answers, [], none, Engine.cpuInfo p⟩ _ _ body
  cases answers with
  | nil =>
    simp only [ite_true]
    refine exit_reply p s tid (next := afterCleanup s.external tid t work) current found phase ?_
      (VM.areasKept_of_memory rfl rfl) rfl ?_
    · simp only [runOutcome, advanceExit, wrapped, bind, Except.bind]
      rfl
    · change ((s.external.modifyTask tid _).task? tid).any _ = false
      simp [task?_modifyTask, found, Task.exitWork]
  | cons a rest =>
    have extra : runOutcome s.external (a :: rest) (advanceExit work) (Engine.cpuInfo p) = .error (.input .extra) := by
      simp only [runOutcome, advanceExit, wrapped, bind, Except.bind]
      rfl
    obtain ⟨ref, atTask, same⟩ := taskAt?_of_task? found
    have noPending : s.external.pendingSyscall? tid = none := by
      simp [KernelData.pendingSyscall?, atTask, same, phase, Task.Phase.syscallEntry?]
    simp [Engine.step, current, noPending, found, phase, extra, Step.Result.ofStop]

/-- Scheduling a child that has already entered exit work never installs a user
context. A running peer may first be parked. The child task and all pipes survive. -/
theorem exit_schedule_frame {p : Machine.Platform} {j u : KernelState} {tid : Tid} {t work log}
    (found : j.external.task? tid = some t) (phase : t.phase = .exiting work)
    (step : Engine.step p j (.schedule tid) = .next u log) :
    log = [] ∧ u.external.current = some tid ∧ u.external.task? tid = some t ∧
      u.external.pipes = j.external.pipes := by
  obtain ⟨ref,registered,target⟩ := taskAt?_of_task? found
  have workFound : t.exitWork = some work := by simp [Task.exitWork,phase]
  cases active : j.external.current with
  | none =>
    cases ready : j.external.notifyingChild with
    | some _ => simp [Engine.step,active,ready] at step
    | none =>
      rw [select_exit p j tid active ready found phase] at step
      obtain ⟨rfl,rfl⟩ := Step.Result.next.inj step
      exact ⟨rfl,rfl,found,rfl⟩
  | some other =>
    simp only [Engine.step, active, Option.isNone_some, Bool.false_and, Bool.false_eq_true, ite_false] at step
    unfold Engine.schedule at step
    by_cases same : other = tid
    · subst other
      simp [registered,target,active,phase] at step
      obtain ⟨rfl,rfl⟩ := step
      exact ⟨rfl,active,found,rfl⟩
    · cases existsPeer : j.external.task? other with
      | none => simp [registered,target,active,same,phase,existsPeer] at step
      | some peer =>
        cases running : peer.phase <;>
          simp [registered,target,active,same,phase,existsPeer,running,workFound] at step
        all_goals first
          | obtain ⟨rfl,rfl⟩ := step; exact ⟨rfl,rfl,found,rfl⟩
          | skip
        by_cases shadow : (Machine.ThreadContext.capture j).inShadow = true
        · simp [shadow] at step
        by_cases debug : Machine.debugPending j = true
        · simp [shadow,debug] at step
        by_cases ring : j.CPL = 3
        · simp [shadow,debug,ring] at step
          obtain ⟨rfl,rfl⟩ := step
          exact ⟨rfl,rfl,by change (j.external.setTask other _).task? tid = some t; rwa [task?_setTask, ite_eq_right same],rfl⟩
        · simp [shadow,debug,ring] at step

/-- Every admitted schedule of an exiting child is a silent joint schedule, even
when the outgoing task was still in user mode. -/
theorem align_exit_schedule {tid : Tid} {left right : PipeId} {j u : KernelState}
    {log t work prior soloEvents jointTail soloTail}
    (found : j.external.task? tid = some t) (phase : t.phase = .exiting work)
    (step : Engine.step P j (.schedule tid) = .next u log)
    (rest : ReplayAlignment tid left right prior soloEvents jointTail soloTail) :
    ReplayAlignment tid left right prior soloEvents (⟨j,.schedule tid,u,log⟩ :: jointTail) soloTail := by
  obtain ⟨rfl,_,_,pipes⟩ := exit_schedule_frame found phase step
  exact .jointSchedule ⟨rfl,rfl,by simp [Llama2c.pipeBytes,KernelData.pipe?,pipes]⟩ rest

/-- An accepted joint cleanup reply has no events and preserves the sink. Its
pre-state commits the exit status already observed on the solo side. -/
theorem align_cleanup {tid : Tid} {left right : PipeId} {j u : KernelState}
    {answers log t work prior soloEvents jointTail soloTail}
    (current : j.external.current = some tid) (found : j.external.task? tid = some t)
    (phase : t.phase = .exiting work) (stage : work.stage = .cleanup) (started : work.childTidStore = none)
    (robust : t.robustHead = 0) (privateSpace : Exit.mmShared j.external tid t = false)
    (actual : Engine.step P j (.reply answers) = .next u log)
    (already : Event.exit tid.toProcessId work.status ∈ soloEvents)
    (rest : ReplayAlignment tid left right prior soloEvents jointTail soloTail) :
    ReplayAlignment tid left right prior soloEvents (⟨j,.reply answers,u,log⟩ :: jointTail) soloTail := by
  rw [cleanup_packet current found phase stage started robust privateSpace] at actual
  split at actual
  · obtain ⟨rfl, rfl⟩ := Step.Result.next.inj actual
    apply ReplayAlignment.jointExit _ (by simpa using rest)
    refine ⟨work.status,?_,already,by simp,rfl⟩
    change (do
      if j.external.current == some tid then return (← (← j.external.task? tid).exitWork).status
      guard (j.external.current.isNone && j.external.notifyingChild == some tid.toProcessId)
      let p ← j.external.process? tid.toProcessId
      p.exitStatus <|> p.groupExit <|> p.leaderExitStatus) = some work.status
    simp [current,found,Task.exitWork,phase]
  · contradiction

/-- A selected edge of an exiting child can only schedule it or answer its exit work. -/
theorem selected_exiting {j u : KernelState} {tid : Tid} {t w d log}
    (found : j.external.task? tid = some t) (phase : t.phase = .exiting w)
    (unpublished : ∀ ans, d = .reply ans → j.external.current = none → j.external.notifyingChild ≠ some tid.toProcessId)
    (selected : ProvableZdr.Gate.Proof.ChildSink.selected tid ⟨j,d,u,log⟩ = true) (step : Engine.step P j d = .next u log) :
    d = .schedule tid ∨ ∃ ans, d = .reply ans ∧ j.external.current = some tid := by
  cases d <;> simp only [ProvableZdr.Gate.Proof.ChildSink.selected] at selected
  case schedule id => exact .inl (congrArg Decision.schedule (beq_iff_eq.mp selected))
  case reply ans =>
    refine .inr ⟨ans,rfl,?_⟩
    rcases Bool.or_eq_true_iff.mp selected with yes | yes
    · exact beq_iff_eq.mp yes
    · obtain ⟨h,n⟩ := Bool.and_eq_true_iff.mp yes
      exact False.elim (unpublished ans rfl (Option.isNone_iff_eq_none.mp h) (beq_iff_eq.mp n))
  case run _ =>
    have active : j.external.current = some tid := beq_iff_eq.mp selected
    obtain ⟨ref,lookup,target⟩ := taskAt?_of_task? found
    simp [Engine.step,active,KernelData.userExecution?,lookup,target,phase,Task.Phase.isUser] at step
  case resume id ans =>
    cases beq_iff_eq.mp selected
    by_cases notify : j.external.current.isNone && j.external.notifyingChild.isSome <;>
      simp [Engine.step,notify,found,phase,Task.exitWork] at step
  all_goals contradiction

end ProvableZdr.Gate.FrameProofs
